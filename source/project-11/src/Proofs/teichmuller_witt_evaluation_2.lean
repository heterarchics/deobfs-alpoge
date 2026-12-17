import Proofs.witt_vector_approximation
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.Polynomial.Vieta
import Proofs.witt_vector_truncation_5
import Proofs.witt_variable_norm_ball
import Proofs.poly_coeff_hasse_deriv

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions Polynomial
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

private def variable_injection_left {σ ι ψ : Type} (n : ℕ) (v : tree_node_tree_pullback_submodule fun _ : σ => n) : tree_node_tree_pullback_submodule fun _ : (σ ⊕ ι) ⊕ ψ => n :=
  ⟨(.inl (.inl v.1.1), v.1.2), v.2⟩

private def variable_injection_right {ι φ ζ : Type} (n : ℕ) (f : φ) (v : tree_node_tree_pullback_submodule fun _ : ζ => n) :
    tree_node_tree_pullback_submodule fun _ : ι ⊕ (φ × ζ ⊕ φ) => n :=
  ⟨(.inr (.inl (f, v.1.1)), v.1.2), v.2⟩

private def polynomial_X_pow_times_renamed {ι φ ζ : Type} (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n) (f : φ)
    (R : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ζ => n) : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι ⊕ (φ × ζ ⊕ φ) => n :=
  MvPolynomial.X ⟨(.inr (.inr f), 0), hn⟩ ^ p ^ (n - 1) * MvPolynomial.rename (variable_injection_right n f) R

private theorem ev_rename_eq {ι κ S : Type} {p : ℕ} [Fact p.Prime] [CommRing S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S]
    {n : ℕ} (z : witt_vector_family p κ S) (g : tree_node_tree_pullback_submodule (fun _ : ι => n) → tree_node_tree_pullback_submodule fun _ : κ => n)
    (Q : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι => n) :
    ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ z (MvPolynomial.rename g Q) =
      MvPolynomial.aeval (fun v => (z (g v).1.1).coeff (g v).1.2) Q :=
  MvPolynomial.aeval_rename _ _ _

private theorem teichmuller_eval_rename_single {ι φ ζ S : Type} {p : ℕ} [Fact p.Prime] [CommRing S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S]
    {n : ℕ} (hn : 0 < n) (x : witt_vector_family p ι S) (Z : φ → witt_vector_family p ζ S) (β : φ → WittVector p S) (f : φ)
    (R : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ζ => n) :
    ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (witt_vector_height_assembly.witt_vector_poly_eval.witt_sum_inl_inr x Z β) (polynomial_X_pow_times_renamed p hn f R) =
        scaled_left_sum (β f) R (Z f) := by
  rw [polynomial_X_pow_times_renamed, map_mul, map_pow, ev_rename_eq]
  exact congrArg₂ (· * ·) (congrArg (· ^ p ^ (n - 1)) (MvPolynomial.aeval_X _ _)) rfl

private theorem teichmuller_eval_rename_inl {σ ι φ ζ S : Type} {p : ℕ} [Fact p.Prime] [CommRing S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S]
    {n : ℕ} (x : witt_vector_family p (σ ⊕ ι) S) (Z : φ → witt_vector_family p ζ S) (β : φ → WittVector p S)
    (Q : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : σ => n) :
    ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (witt_vector_height_assembly.witt_vector_poly_eval.witt_sum_inl_inr x Z β) (MvPolynomial.rename (variable_injection_left n) Q) =
      ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => x (.inl l)) Q :=
  ev_rename_eq _ _ _

private theorem teichmuller_main_existence {γ σ ν ζ φ : Type} [Nonempty φ] {𝒜 : auxiliary_polynomial_data_multivariate_polynomial_homogeneous γ (σ ⊕ ν) ζ φ}
    {I : Ideal (MvPolynomial γ ℤ)} {M E n k k' : ℕ} {τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ}
    {ℬ : auxiliary_polynomial_data_multivariate_polynomial_homogeneous γ (σ ⊕ Option ν) (valuation_filtration_witt_vectors.witt_index_type 𝒜.W.natDegree M ζ) φ} (hn : 0 < n)
    (hM : ∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M) (cylinder_indicator : 𝒜.separable_root_condition_separable_witt_p_adic_height I)
    (hτ : valuation_filtration_witt_vectors.power_sum_identity_valuation_filtration_witt_vectors E τ) (hℬ : valuation_filtration_witt_vectors.witt_auxiliary_structure 𝒜 M τ ℬ)
    (tr : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η ζ Ω : Type) [Field Ω]
      [Algebra K Ω] (x : η → WittVector p Ω) (ε : Fin 𝒜.W.natDegree → WittVector p Ω)
      (Z : Fin 𝒜.W.natDegree → ζ → WittVector p Ω) (a : ζ → Fin (M + 1) → η)
      (R : computable_with_exp_bound K fun _ : ζ => n), (∀ i, (valuation_filtration_witt_vectors.derivative_product_eval_times_element ε i).coeff 0 ≠ 0) →
      (∀ j < 𝒜.W.natDegree, ∃ l, (∏ i, (X - C (ε i))).coeff j = x l) →
      (∀ i w, ε i ^ M * Z i w = ∑ j, x (a w j) * ε i ^ (M - j)) →
      R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 ((k + 1 : ℕ) : ℝ) →
      ∑ i, (valuation_filtration_witt_vectors.derivative_product_eval_times_element ε i).coeff 0 ^ (E * p ^ (n - 1)) * ev K _ (Z i) R ∈
          valuation_filtration_witt_vectors.witt_vector_weight_submodule p K n x k')
    {p : ℕ} [Fact p.Prime] {c : γ → WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} (hc : ideal_vanishes_at_point_multivariate_polynomial_homogeneous I c) {m : ℕ}
    (A : Fin m → computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : σ => n) (R : Fin m → φ → computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ζ => n)
    (hR : ∀ i f, R i f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k) (hh : MvPolynomial σ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
    (H : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (x : witt_vector_family p (σ ⊕ ν) S)
      (Θ : WittVector p S) (β : φ → WittVector p S) (Z : φ → witt_vector_family p ζ S),
      let c' := fun g => WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c g)
      (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' x 𝒜.D).coeff 0 ≠ 0 → polynomial_eval_via_hom c' x Θ 𝒜.W = 0 →
      (∀ f i, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' x 𝒜.D * Z f i = polynomial_eval_via_hom c' x Θ (𝒜.z f i)) →
      (∀ f, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' x 𝒜.D * β f = polynomial_eval_via_hom c' x Θ (𝒜.β f)) →
      ∃ q : Fin m → S, (∀ i f, q i = scaled_left_sum (β f) (R i f) (Z f)) ∧
        ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => x (.inl l)) (map_stab p (fun _ : σ => n) _ hh) =
          ∑ i, ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => x (.inl l)) (A i) * q i)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω] (x : witt_vector_family p (σ ⊕ Option ν) Ω)
    (hinj : Function.Injective (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : σ ⊕ Option ν => n) x))
    (hD : (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous
        (fun g => WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω) (c g)) x ℬ.D).coeff 0 ≠ 0) :
    ∃ q : Fin m → Ω, (∀ i f (combined_structural_conditions_analytic_coordinate_subalgebra : witt_vector_family p (valuation_filtration_witt_vectors.witt_index_type 𝒜.W.natDegree M ζ) Ω) (β : WittVector
        p Ω),
      (∀ w, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (fun g => WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω) (c g)) x ℬ.D * combined_structural_conditions_analytic_coordinate_subalgebra w =
        polynomial_eval_via_hom (fun g => WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω) (c g)) x 0 (ℬ.z f w)) →
      mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (fun g => WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω) (c g)) x ℬ.D * β =
        polynomial_eval_via_hom (fun g => WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω) (c g)) x 0 (ℬ.β f) →
      ∃ P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p
          (fun _ : valuation_filtration_witt_vectors.witt_index_type 𝒜.W.natDegree M ζ => n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((k' + 1 : ℕ) : ℝ),
        q i = scaled_left_sum β P combined_structural_conditions_analytic_coordinate_subalgebra) ∧
      ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => x (.inl l)) (map_stab p (fun _ : σ => n) _ hh) =
        ∑ i, ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => x (.inl l)) (A i) * q i := by
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω).injective p
  set c' : γ → WittVector p Ω := fun g => WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω) (c g) with hc'
  have hunit : IsUnit (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' x ℬ.D) := WittVector.isUnit_of_coeff_zero_ne_zero _ hD
  obtain ⟨u, hu, h_dual_deriv, hf⟩ := hℬ.values (WittVector p Ω) c' x hunit
  set cc : WittVector p Ω →+* Ω := WittVector.constantCoeff with hcc
  set x' : witt_vector_family p (σ ⊕ ν) Ω := x ∘ Sum.map id some with hx'
  set χ := mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' x' with hχ
  set ϑ := x (.inr none) with h_threshold_pos
  have h_pos_zero_two : cc.comp χ = mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (cc ∘ c') (cc ∘ x') := valuation_filtration_witt_vectors.aeval_comp_rename_x cc c' x'
  have hc0 : ideal_vanishes_at_point_multivariate_polynomial_homogeneous I (cc ∘ c') :=
    valuation_filtration_witt_vectors.avoid_ideal_preserved_under_map (cc.comp (WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω))) hc
  have hD0 : cc (χ 𝒜.D) ≠ 0 := (h_dual_deriv.map cc).ne_zero
  have hsep : ((𝒜.W.map χ).map cc).Separable := by
    rw [Polynomial.map_map, h_pos_zero_two, Polynomial.separable_def]
    refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed Ω Ω _ _).2 fun a => ?_
    rw [Polynomial.coe_aeval_eq_eval, Polynomial.derivative_map, Polynomial.eval_map,
      Polynomial.eval_map]
    by_contra! h
    have h_eval_ne_zero : mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (cc ∘ c') (cc ∘ x') 𝒜.D ≠ 0 := by rw [← h_pos_zero_two]; exact hD0
    exact cylinder_indicator Ω (cc ∘ c') (cc ∘ x') a hc0 h_eval_ne_zero h.1 h.2
  obtain ⟨witt_vector_root_data, h_root_exist, h_witt_vector_root⟩ := valuation_filtration_witt_vectors.monic_witt_poly_splits_with_distinct_roots_proof p Ω (𝒜.W.map χ) (𝒜.monic.map χ) hsep
  have total_coeff_degree : (𝒜.W.map χ).natDegree = 𝒜.W.natDegree := 𝒜.monic.natDegree_map χ
  set Θ : Fin 𝒜.W.natDegree → WittVector p Ω := fun i => witt_vector_root_data (finCongr total_coeff_degree.symm i) with hΘ
  have hW : 𝒜.W.map χ = ∏ i, (X - C (Θ i)) :=
    h_root_exist.trans (Fintype.prod_equiv (finCongr total_coeff_degree) _ _ fun i => rfl)
  have cc_injective : Function.Injective fun i => cc (Θ i) := h_witt_vector_root.comp (finCongr total_coeff_degree.symm).injective
  have hu0 : cc u ≠ 0 := fun h0 => by
    have := congrArg cc hu
    rw [map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  have eval_nonzero : cc ((𝒜.W.map χ).eval ϑ) ≠ 0 := by
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, h_pos_zero_two]
    have e1 : cc ∘ c' = algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω ∘ fun g => (c g).coeff 0 :=
      funext fun g => WittVector.map_coeff _ _ _
    rw [e1]
    exact valuation_filtration_witt_vectors.monic_poly_eval_nonzero_coeff p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) hn x hinj (Sum.map id some)
        (.inr none)
      (by rintro (l | l) <;> simp) (fun g => (c g).coeff 0) 𝒜.W 𝒜.monic
  have h_cc_nonzero : cc ((∏ i, (X - C (Θ i))).eval ϑ * u) ≠ 0 := by
    rw [← hW, map_mul]
    exact mul_ne_zero eval_nonzero hu0
  have hu' : u * (derivative (∏ i, (X - C (Θ i)))).eval ϑ = 1 := by rw [← hW]; exact hu
  obtain ⟨hε, h_deg, exp_nilpotent_intertiner⟩ := hasse_derivative_coefficient_identities.truncated_statement_hasse_derivative_coefficient_identities Θ ϑ u hu'
    fun h0 => h_cc_nonzero (by rw [h0, map_zero])
  set ε : Fin 𝒜.W.natDegree → WittVector p Ω :=
    fun i => (∏ j ∈ Finset.univ.erase i, (ϑ - Θ j)) * u with set_eps
  have hε0 : ∀ i, cc (ε i) ≠ 0 := fun i h0 => h_cc_nonzero (by rw [← hε i, map_mul, h0, zero_mul])
  have h_cc_injective : Function.Injective fun i => cc (ε i) := by
    intro i j hij
    have hi := congrArg cc (hε i)
    have hj := congrArg cc (hε j)
    rw [map_mul, map_sub] at hi hj
    dsimp only at hij
    have : cc ϑ - cc (Θ i) = cc ϑ - cc (Θ j) := mul_left_cancel₀ (hε0 i) (by rw [hi, hij, hj])
    exact cc_injective (sub_right_inj.1 this)
  have hwt : ∀ i, (valuation_filtration_witt_vectors.derivative_product_eval_times_element ε i).coeff 0 ≠ 0 :=
      valuation_filtration_witt_vectors.witt_coeff_zero_nonzero_preserved p ε hε0 h_cc_injective
  have rep_zero_witness : (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' x' 𝒜.D).coeff 0 ≠ 0 := hD0
  set valuation_finsupp_type := h_dual_deriv.unit with h_etale_chart
  have h_witt_vector_eq : (valuation_finsupp_type : WittVector p Ω) = χ 𝒜.D := h_dual_deriv.unit_spec
  have bounded_integral_power_and_root : ∀ i, polynomial_eval_via_hom c' x' (Θ i) 𝒜.W = 0 := fun i => by
    rw [polynomial_eval_via_hom, ← Polynomial.eval_map, hW, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have h_char_eval : ∀ j f w,
      χ 𝒜.D * (↑valuation_finsupp_type⁻¹ * ((𝒜.z f w).map χ).eval (Θ j)) = polynomial_eval_via_hom c' x' (Θ j) (𝒜.z f w) :=
    fun j f w => by rw [← h_witt_vector_eq, Units.mul_inv_cancel_left, Polynomial.eval_map]; rfl
  have theta_matrix_eq : ∀ j f, χ 𝒜.D * (↑valuation_finsupp_type⁻¹ * ((𝒜.β f).map χ).eval (Θ j)) = polynomial_eval_via_hom c' x' (Θ j)
      (𝒜.β f) :=
    fun j f => by rw [← h_witt_vector_eq, Units.mul_inv_cancel_left, Polynomial.eval_map]; rfl
  have H1 := fun j => H Ω x' (Θ j) (fun f => ↑valuation_finsupp_type⁻¹ * ((𝒜.β f).map χ).eval (Θ j))
    (fun f w => ↑valuation_finsupp_type⁻¹ * ((𝒜.z f w).map χ).eval (Θ j)) rep_zero_witness (bounded_integral_power_and_root j)
  have H2 : ∀ j, _ := fun j => H1 j (fun f w => h_char_eval j f w) (fun f => theta_matrix_eq j f)
  choose q_form_on_scaled_imaginary_element q_pow_ne_zero q_form_prop using H2
  have h_eval_split_vars_eq : ∀ (combined_structural_conditions_analytic_coordinate_subalgebra : witt_vector_family p (valuation_filtration_witt_vectors.witt_index_type 𝒜.W.natDegree M ζ) Ω) f, (∀ w, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous
      c' x ℬ.D * combined_structural_conditions_analytic_coordinate_subalgebra w =
      polynomial_eval_via_hom c' x 0 (ℬ.z f w)) →
      ∀ j : Fin 𝒜.W.natDegree, (∏ i, (X - C (ε i))).coeff j = combined_structural_conditions_analytic_coordinate_subalgebra (.inl j) := by
    intro combined_structural_conditions_analytic_coordinate_subalgebra f h_combined_conditions j
    obtain ⟨-, -, h_factorization_2⟩ := hf f
    obtain ⟨h_analytic_coord_2, -, -, -⟩ := h_factorization_2 combined_structural_conditions_analytic_coordinate_subalgebra h_combined_conditions
    rw [hW] at h_analytic_coord_2
    exact (h_deg j j.2).trans (h_analytic_coord_2 j).symm
  have hTU : ∀ (combined_structural_conditions_analytic_coordinate_subalgebra : witt_vector_family p (valuation_filtration_witt_vectors.witt_index_type 𝒜.W.natDegree M ζ) Ω) f, (∀ w, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' x
      ℬ.D * combined_structural_conditions_analytic_coordinate_subalgebra w =
      polynomial_eval_via_hom c' x 0 (ℬ.z f w)) → cc (∑ i, valuation_filtration_witt_vectors.derivative_product_eval_times_element ε i ^ E) * cc (combined_structural_conditions_analytic_coordinate_subalgebra
          (.inr (.inr ()))) = 1 := by
    intro combined_structural_conditions_analytic_coordinate_subalgebra f h_combined_conditions
    obtain ⟨-, -, h_factorization_2⟩ := hf f
    obtain ⟨-, -, -, obtained_fourth⟩ := h_factorization_2 combined_structural_conditions_analytic_coordinate_subalgebra h_combined_conditions
    rw [← map_mul, ← hτ (WittVector p Ω) ε, funext (h_eval_split_vars_eq combined_structural_conditions_analytic_coordinate_subalgebra f h_combined_conditions), obtained_fourth, map_one]
  obtain ⟨f₀⟩ := ‹Nonempty φ›
  obtain ⟨dual_basis_pair_for_submodule, h_is_unit_3⟩ := hunit
  have h_eval_split : ∀ w, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' x ℬ.D * ((↑dual_basis_pair_for_submodule⁻¹ : WittVector p Ω) * polynomial_eval_via_hom c' x 0
      (ℬ.z f₀ w)) =
      polynomial_eval_via_hom c' x 0 (ℬ.z f₀ w) := fun w => by rw [← h_is_unit_3, Units.mul_inv_cancel_left]
  have h_log_sum_bound_2 : cc (∑ i, valuation_filtration_witt_vectors.derivative_product_eval_times_element ε i ^ E) ≠ 0 := fun h0 => by
    have := hTU _ f₀ h_eval_split
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  have cc_sum_pow_eq : cc (∑ i, valuation_filtration_witt_vectors.derivative_product_eval_times_element ε i ^ E) ^ p ^ (n - 1) =
      ∑ j, (valuation_filtration_witt_vectors.derivative_product_eval_times_element ε j).coeff 0 ^ (E * p ^ (n - 1)) := by
    rw [map_sum, sum_pow_char_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_pow, pow_mul]
    rfl
  refine ⟨fun i => (cc (∑ i, valuation_filtration_witt_vectors.derivative_product_eval_times_element ε i ^ E) ^ p ^ (n - 1))⁻¹ *
    ∑ j, (valuation_filtration_witt_vectors.derivative_product_eval_times_element ε j).coeff 0 ^ (E * p ^ (n - 1)) * q_form_on_scaled_imaginary_element j i, ?_, ?_⟩
  · intro i f combined_structural_conditions_analytic_coordinate_subalgebra β h_combined_conditions hβ
    obtain ⟨h_lattice_mem, h_hf, h_factorization_2⟩ := hf f
    obtain ⟨h_analytic_coord_2, h_structural, h_analytic_coord, -⟩ := h_factorization_2 combined_structural_conditions_analytic_coordinate_subalgebra h_combined_conditions
    rw [hW] at h_analytic_coord_2 h_structural h_analytic_coord
    set unit_val_x := h_lattice_mem.unit with h_unit_def
    have unit_spec_eq : (unit_val_x : WittVector p Ω) = ((𝒜.β f).map χ).eval ϑ := h_lattice_mem.unit_spec
    set Z' : Fin 𝒜.W.natDegree → Option ζ → WittVector p Ω := fun j o => o.elim
      (↑unit_val_x⁻¹ * ((𝒜.β f).map χ).eval (Θ j)) fun w => ↑valuation_finsupp_type⁻¹ * ((𝒜.z f w).map χ).eval (Θ j) with h_fn
    have hβ' : β = ↑valuation_finsupp_type⁻¹ * ↑unit_val_x := by
      have := h_hf β hβ
      rw [← h_witt_vector_eq, ← unit_spec_eq] at this
      rw [← this, Units.inv_mul_cancel_left]
    have cc_eval_eq : ∀ j, (↑valuation_finsupp_type⁻¹ * ((𝒜.β f).map χ).eval (Θ j) : WittVector p Ω).coeff 0 =
        (Z' j none).coeff 0 * β.coeff 0 := fun j => by
      have e : (↑valuation_finsupp_type⁻¹ * ((𝒜.β f).map χ).eval (Θ j) : WittVector p Ω) = Z' j none * β := by
        simp only [hβ', h_fn, Option.elim]
        calc (↑valuation_finsupp_type⁻¹ * ((𝒜.β f).map χ).eval (Θ j) : WittVector p Ω)
            = ↑valuation_finsupp_type⁻¹ * ((𝒜.β f).map χ).eval (Θ j) * (↑unit_val_x⁻¹ * ↑unit_val_x) := by rw [Units.inv_mul, mul_one]
          _ = _ := by ring
      rw [e, WittVector.mul_coeff_zero]
    set R' : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Option ζ => n) :=
      MvPolynomial.rename (valuation_filtration_witt_vectors.witt_var_option_extend n) (R i f) * MvPolynomial.X ⟨(none, 0), hn⟩ ^ p ^ (n
          - 1)
      with hR'
    have weight_le_one_2 : R' ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((k + 1 : ℕ) : ℝ) := by
      push_cast
      exact mul_mem_valuation_set_graded_ideal_witt_constructions_2 (valuation_filtration_witt_vectors.witt_rename_preserves_norm_ball p _ (hR i f)) (valuation_filtration_witt_vectors.witt_variable_in_norm_ball p _
          hn none)
    have hy : ∀ j, q_form_on_scaled_imaginary_element j i = β.coeff 0 ^ p ^ (n - 1) * ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Option ζ => n) (Z' j) R' :=
        fun j => by
      have e1 : ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Option ζ => n) (Z' j) R' =
          ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ζ => n) (fun w => (↑valuation_finsupp_type⁻¹ : WittVector p Ω) *
          ((𝒜.z f w).map χ).eval (Θ j)) (R i f) * (Z' j none).coeff 0 ^ p ^ (n - 1) := by
        rw [hR', map_mul, map_pow]
        congr 1
        · exact MvPolynomial.aeval_rename _ _ _
        · exact congrArg (· ^ p ^ (n - 1)) (MvPolynomial.aeval_X _ _)
      rw [q_pow_ne_zero j i f, scaled_left_sum, cc_eval_eq j, e1, mul_pow]
      ring
    have h_eps_expansion : ∀ j w, ε j ^ M * Z' j w = ∑ l, combined_structural_conditions_analytic_coordinate_subalgebra (.inr (.inl (w, l))) * ε j ^ (M - l) := by
      intro j w
      cases w with
      | none =>
        exact hasse_derivative_coefficient_identities.unit_scaled_polynomial_coefficient_identity unit_val_x (ε j) _ _ _
          (exp_nilpotent_intertiner M ((𝒜.β f).map χ) j (Polynomial.natDegree_map_le.trans (hM f).1)) h_analytic_coord
      | some w =>
        exact hasse_derivative_coefficient_identities.unit_scaled_polynomial_coefficient_identity valuation_finsupp_type (ε j) _ _ _
          (exp_nilpotent_intertiner M ((𝒜.z f w).map χ) j (Polynomial.natDegree_map_le.trans ((hM f).2 w))) (h_structural w)
    have key := tr p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (valuation_filtration_witt_vectors.witt_index_type 𝒜.W.natDegree M ζ) (Option ζ) Ω combined_structural_conditions_analytic_coordinate_subalgebra ε Z'
      (fun w j => .inr (.inl (w, j)))
      R' hwt (fun j hj => ⟨.inl ⟨j, hj⟩, h_eval_split_vars_eq combined_structural_conditions_analytic_coordinate_subalgebra f h_combined_conditions ⟨j, hj⟩⟩) h_eps_expansion weight_le_one_2
    obtain ⟨P₁, hP₁, p_mem_map_witness⟩ := Submodule.mem_map.1 key
    refine ⟨MvPolynomial.X ⟨(.inr (.inr ()), 0), hn⟩ ^ p ^ (n - 1) * P₁, ?_, ?_⟩
    · have := mul_mem_valuation_set_graded_ideal_witt_constructions_2 (valuation_filtration_witt_vectors.witt_variable_in_norm_ball p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) hn (.inr (.inr ()) :
        valuation_filtration_witt_vectors.witt_index_type 𝒜.W.natDegree M ζ)) hP₁
      convert this using 2
      push_cast
      ring
    · have hX : ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : valuation_filtration_witt_vectors.witt_index_type 𝒜.W.natDegree M ζ => n) combined_structural_conditions_analytic_coordinate_subalgebra
          (MvPolynomial.X ⟨(.inr (.inr ()), 0), hn⟩) = (combined_structural_conditions_analytic_coordinate_subalgebra (.inr (.inr ()))).coeff 0 :=
        MvPolynomial.aeval_X _ _
      have ht : (combined_structural_conditions_analytic_coordinate_subalgebra (.inr (.inr ()))).coeff 0 ^ p ^ (n - 1) =
          (cc (∑ i, valuation_filtration_witt_vectors.derivative_product_eval_times_element ε i ^ E) ^ p ^ (n - 1))⁻¹ := by
        rw [← inv_pow, ← eq_inv_of_mul_eq_one_right (hTU combined_structural_conditions_analytic_coordinate_subalgebra f h_combined_conditions)]
        rfl
      rw [scaled_left_sum, map_mul, map_pow, hX, ht]
      erw [p_mem_map_witness]
      simp only [hy, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
  · have e : ∀ j, ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => x (.inl l)) (map_stab p (fun _ : σ => n) _ hh) =
        ∑ i, ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => x (.inl l)) (A i) * q_form_on_scaled_imaginary_element j i := q_form_prop
    symm
    calc ∑ i, ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => x (.inl l)) (A i) *
          ((cc (∑ i, valuation_filtration_witt_vectors.derivative_product_eval_times_element ε i ^ E) ^ p ^ (n - 1))⁻¹ *
          ∑ j, (valuation_filtration_witt_vectors.derivative_product_eval_times_element ε j).coeff 0 ^ (E * p ^ (n - 1)) * q_form_on_scaled_imaginary_element j i)
        = (cc (∑ i, valuation_filtration_witt_vectors.derivative_product_eval_times_element ε i ^ E) ^ p ^ (n - 1))⁻¹ *
          ∑ j, (valuation_filtration_witt_vectors.derivative_product_eval_times_element ε j).coeff 0 ^ (E * p ^ (n - 1)) *
          ∑ i, ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => x (.inl l)) (A i) * q_form_on_scaled_imaginary_element j i := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      _ = (cc (∑ i, valuation_filtration_witt_vectors.derivative_product_eval_times_element ε i ^ E) ^ p ^ (n - 1))⁻¹ *
          ∑ j, (valuation_filtration_witt_vectors.derivative_product_eval_times_element ε j).coeff 0 ^ (E * p ^ (n - 1)) *
          ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => x (.inl l)) (map_stab p (fun _ : σ => n) _ hh) := by
          simp only [← e]
      _ = _ := by
          rw [← Finset.sum_mul, ← cc_sum_pow_eq, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ h_log_sum_bound_2), one_mul]

private theorem teichmuller_inductive_step {γ σ ν ζ φ : Type} [Nonempty φ] {𝒜 : auxiliary_polynomial_data_multivariate_polynomial_homogeneous γ (σ ⊕ ν) ζ
    φ}
    {I : Ideal (MvPolynomial γ ℤ)} {M E n k k' kt e : ℕ} {τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ}
    {ℬ : auxiliary_polynomial_data_multivariate_polynomial_homogeneous γ (σ ⊕ Option ν) (valuation_filtration_witt_vectors.witt_index_type 𝒜.W.natDegree M ζ) φ} (hn : 0 < n)
        (hk : k ≤ kt)
    (hk' : k' + 1 ≤ kt)
    (hM : ∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M) (cylinder_indicator : 𝒜.separable_root_condition_separable_witt_p_adic_height I)
    (hτ : valuation_filtration_witt_vectors.power_sum_identity_valuation_filtration_witt_vectors E τ) (hℬ : valuation_filtration_witt_vectors.witt_auxiliary_structure 𝒜 M τ ℬ)
    (tr : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η ζ Ω : Type) [Field Ω]
      [Algebra K Ω] (x : η → WittVector p Ω) (ε : Fin 𝒜.W.natDegree → WittVector p Ω)
      (Z : Fin 𝒜.W.natDegree → ζ → WittVector p Ω) (a : ζ → Fin (M + 1) → η)
      (R : computable_with_exp_bound K fun _ : ζ => n), (∀ i, (valuation_filtration_witt_vectors.derivative_product_eval_times_element ε i).coeff 0 ≠ 0) →
      (∀ j < 𝒜.W.natDegree, ∃ l, (∏ i, (X - C (ε i))).coeff j = x l) →
      (∀ i w, ε i ^ M * Z i w = ∑ j, x (a w j) * ε i ^ (M - j)) →
      R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 ((k + 1 : ℕ) : ℝ) →
      ∑ i, (valuation_filtration_witt_vectors.derivative_product_eval_times_element ε i).coeff 0 ^ (E * p ^ (n - 1)) * ev K _ (Z i) R ∈
          valuation_filtration_witt_vectors.witt_vector_weight_submodule p K n x k')
    {p : ℕ} [Fact p.Prime] {c : γ → WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} (hc : ideal_vanishes_at_point_multivariate_polynomial_homogeneous I c)
    (imp : approximation_property_def_witt_vector_approximation_2 𝒜 p n k e c) : approximation_property_def_witt_vector_approximation_2 ℬ p n kt e c := by
  obtain ⟨m, A, R, hh, h0, he, h_coeff_bounded_2, H⟩ := imp
  have hA : ∀ i, A i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((kt : ℕ) : ℝ) := fun i =>
    mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 (h_coeff_bounded_2 i).1 a ha).trans (Nat.cast_le.2 hk)
  rcases witt_vector_height_assembly.witt_vector_poly_eval.main_dichotomy_or_existence ℬ hℬ.trivial p n hn c with
    house_zero_eq_zero_house_function_and_theta_polynomials | ⟨Ω, _, _, _, x₀, Z₀, β₀, hinj, h_eventually_2, zero_set_exists, hβ₀, hG⟩
  · refine ⟨m, A, fun _ _ => 0, hh, h0, he, fun i => ⟨hA i, fun _ => Submodule.zero_mem _⟩, ?_⟩
    intro S _ _ _ x Θ β Z _ hD
    exact absurd (house_zero_eq_zero_house_function_and_theta_polynomials S x) hD
  obtain ⟨q₀, hq₀, h_sum_eq_n⟩ :=
    teichmuller_main_existence hn hM cylinder_indicator hτ hℬ tr hc A R (fun i f => (h_coeff_bounded_2 i).2 f) hh H Ω x₀ hinj h_eventually_2
  choose P hP h_pow_bound_3 using fun i f => hq₀ i f (Z₀ f) (β₀ f) (zero_set_exists f) (hβ₀ f)
  obtain ⟨f₀⟩ := ‹Nonempty φ›
  refine ⟨m, A, P, hh, h0, he, fun i => ⟨hA i, fun f =>
    mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 (hP i f) a ha).trans (Nat.cast_le.2 hk')⟩, ?_⟩
  intro S _ _ _ x Θ β Z _ hD hΘ morphism_evaluation_at_points hβ
  have key := fun G hG₀ => hG G hG₀ S x Θ Z β hD hΘ morphism_evaluation_at_points hβ
  refine ⟨fun i => scaled_left_sum (β f₀) (P i f₀) (Z f₀), fun i f => ?_, ?_⟩
  · have := key (polynomial_X_pow_times_renamed p hn f₀ (P i f₀) - polynomial_X_pow_times_renamed p hn f (P i f))
      (by rw [map_sub, teichmuller_eval_rename_single, teichmuller_eval_rename_single, ← h_pow_bound_3, ← h_pow_bound_3, sub_self])
    rwa [map_sub, teichmuller_eval_rename_single, teichmuller_eval_rename_single, sub_eq_zero] at this
  · have := key (MvPolynomial.rename (variable_injection_left n) (map_stab p _ _ hh) -
        ∑ i, MvPolynomial.rename (variable_injection_left n) (A i) * polynomial_X_pow_times_renamed p hn f₀ (P i f₀))
      (by simp only [map_sub, map_sum, map_mul, teichmuller_eval_rename_inl, teichmuller_eval_rename_single, ← h_pow_bound_3]; rw [h_sum_eq_n, sub_self])
    simpa only [map_sub, map_sum, map_mul, teichmuller_eval_rename_inl, teichmuller_eval_rename_single, sub_eq_zero] using this

private theorem witt_pow_coeff_zero {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] (w : WittVector p S)
    (m : ℕ) :
    (w ^ m).coeff 0 = w.coeff 0 ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, WittVector.mul_coeff_zero, ih, pow_succ]

private theorem dominates_tower.g_lower_bound_linear {a : ℕ} {G : ℕ → ℕ} (hG : dominates_tower a G) (b : ℕ) : b + 2 ≤ G b := by
  have h1 : a + b + 2 ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _
  have h2 := hG.2 b
  unfold tower_growth_function_number_field_approximation_and_witt_vectors at h2
  omega

private theorem dominates_tower.growth_lower_bound_doubled {a : ℕ} {G : ℕ → ℕ} (hG : dominates_tower a G) (b : ℕ) : 2 * b + 4 ≤ G b := by
  have h0 : 2 * b + 4 ≤ (b + 2) ^ 2 := by nlinarith
  have h1 : (b + 2) ^ 2 ≤ (a + b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have he : 2 ≤ (a + 10) ^ 2 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2)
  have h2 : (a + b + 2) ^ 2 ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) he
  have h3 : (a + b + 2) ^ (a + 10) ^ 2 ≤ G b := hG.2 b
  exact h0.trans (h1.trans (h2.trans h3))

private theorem dominates_tower.iterate_monotone_growth_function_lower_bounds_2 {a : ℕ} {G : ℕ → ℕ} (hG : dominates_tower a G) (b : ℕ) :
    Monotone fun i => G^[i] b := by
  refine monotone_nat_of_le_succ fun i => ?_
  rw [Function.iterate_succ_apply']
  exact (Nat.le_add_right _ 2).trans (hG.g_lower_bound_linear _)

private theorem field_lifting_and_implicit_function.exp_ratio_inequality {a : ℕ} {G G' : ℕ → ℕ} (h : field_lifting_and_implicit_function a G G') (b : ℕ) :
    G (b + 1) + b + 1 ≤ G' b := by
  have hG := h.1
  have eval_rename_sum_inr_eq_aeval_map : G^[3] b = G (G (G b)) := rfl
  have h3 : G^[3] b ≤ G^[9] b := hG.iterate_monotone_growth_function_lower_bounds_2 b (by norm_num)
  have hb1 : G (b + 1) ≤ G (G b) := hG.1 ((Nat.le_add_right _ 1).trans (hG.g_lower_bound_linear b))
  have hy : G b + 2 ≤ G (G b) := hG.g_lower_bound_linear _
  have hb : b + 2 ≤ G b := hG.g_lower_bound_linear b
  have hd := hG.growth_lower_bound_doubled (G (G b))
  have := h.2 b
  omega

theorem graph_property_transfer_second_to_third_number_field_approximation_and_witt_vectors_2 : graph_property_transfer_second_to_third_number_field_approximation_and_witt_vectors_3 := by
  intro a G G' reduce_polynomial_identity_to_S pred_trace N M n k hna hn
  obtain ⟨E, k₀, desc_factor, hE, tr⟩ := pred_trace N M n (k + 1) hna hn
  refine ⟨E, k + k₀ + 1, ?_, hE, by omega, ?_⟩
  · have := reduce_polynomial_identity_to_S.exp_ratio_inequality (N + M + k)
    have e : N + M + (k + 1) = N + M + k + 1 := by omega
    rw [e] at desc_factor
    omega
  intro γ σ ν ζ φ _ _ 𝒜 I τ ℬ hN hM cylinder_indicator hτ hℬ p _ c e hc imp
  subst hN
  refine teichmuller_inductive_step (k' := k₀) (kt := k + k₀ + 1) hn (by omega) (by omega) hM cylinder_indicator hτ hℬ ?_
    hc imp
  intro p _ K _ _ η ζ' Ω _ _ x ε Z b R hw h_deg exp_nilpotent_intertiner hR
  have key := tr p K η ζ' Ω x ε Z b R hw h_deg exp_nilpotent_intertiner hR
  convert key using 2 with i
  rw [witt_pow_coeff_zero, pow_mul]

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
