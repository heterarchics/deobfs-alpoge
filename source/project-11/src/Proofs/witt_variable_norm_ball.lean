import Proofs.witt_vector_filtration_5
import Proofs.witt_vector_valuation_filtration
import Proofs.witt_vector_coefficient_maps
import Proofs.witt_vector_truncation_2
import Proofs.poly_coeff_hasse_deriv
import Proofs.witt_vector_hensel
import Proofs.weight_submodule_monotone
import Proofs.teichmuller_lift_precision
import Proofs.teichmuller_monomial_valuation
import Proofs.graded_submodule_witt_vectors
import Proofs.witt_verschiebung_frobenius

section

noncomputable section

namespace multivariate_polynomial_homogeneous.valuation_filtration_witt_vectors

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions Polynomial

variable {γ ι : Type}

theorem aeval_comp_rename_x {S T : Type} [CommRing S] [CommRing T] (f : S →+* T) (c : γ → S)
    (x : ι → S) : f.comp (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x) = mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (f ∘ c) (f ∘ x) :=
  MvPolynomial.ringHom_ext
      (fun _ => by simp [mv_polynomial_eval_hom_multivariate_polynomial_homogeneous]) fun i => by cases i <;> simp [mv_polynomial_eval_hom_multivariate_polynomial_homogeneous]

theorem avoid_ideal_preserved_under_map {S T : Type} [CommRing S] [CommRing T] (f : S →+* T)
    {I : Ideal (MvPolynomial γ ℤ)} {c : γ → S} (h : ideal_vanishes_at_point_multivariate_polynomial_homogeneous I c) : ideal_vanishes_at_point_multivariate_polynomial_homogeneous I
        (f ∘ c) :=
  fun g hg => by
    simpa [MvPolynomial.comp_aeval_apply, Function.comp_def] using congrArg f.toIntAlgHom (h g hg)

theorem monic_poly_eval_nonzero_coeff (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {Ω : Type}
    [Field Ω] [Algebra K Ω] {n : ℕ} (hn : 0 < n) (x : witt_vector_family p ι Ω)
    (hx : Function.Injective (ev K (fun _ : ι => n) x)) {κ : Type} (e : κ → ι) (θ : ι)
    (he : ∀ l, e l ≠ θ) (c : γ → K) (W : (MvPolynomial (γ ⊕ κ) ℤ)[X]) (hW : W.Monic) :
    W.eval₂ (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (algebraMap K Ω ∘ c)
        fun l => (x (e l)).coeff 0) ((x θ).coeff 0) ≠ 0 := by
  classical
  let v : ι → computable_with_exp_bound K fun _ : ι => n := fun l => MvPolynomial.X ⟨(l, 0), hn⟩
  let h : MvPolynomial (γ ⊕ κ) ℤ →+* computable_with_exp_bound K
      fun _ : ι => n := mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (MvPolynomial.C ∘ c) (v ∘ e)
  let φ : computable_with_exp_bound K (fun _ : ι => n) →ₐ[K] (computable_with_exp_bound K fun _ : ι => n)[X] :=
    MvPolynomial.aeval fun w => if w = ⟨(θ, 0), hn⟩ then X else C (MvPolynomial.X w)
  have hφ : (φ : computable_with_exp_bound K (fun _ : ι => n) →+* (computable_with_exp_bound K fun _ : ι => n)[X]).comp h = C.comp h := by
    refine MvPolynomial.ringHom_ext (fun _ => by simp [h, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous]) fun i => ?_
    rcases i with g | l
    · simp [h, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous, φ]
    · have kernel_nonzero : (⟨(e l, 0), hn⟩ : tree_node_tree_pullback_submodule fun _ : ι => n) ≠ ⟨(θ, 0), hn⟩ := fun h' =>
        he l (congrArg (fun w : tree_node_tree_pullback_submodule fun _ : ι => n => w.1.1) h')
      simp only [h, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous, RingHom.coe_comp, Function.comp_apply,
          MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_X, Sum.elim_inr, v]
      exact (MvPolynomial.aeval_X _ _).trans (ite_eq_right_iff.2 fun h' => (kernel_nonzero h').elim)
  have hQ : (φ : computable_with_exp_bound K (fun _ : ι => n) →+* (computable_with_exp_bound K fun _ : ι => n)[X]) (W.eval₂ h (v θ)) =
      W.map h := by
    have hX : (φ : computable_with_exp_bound K (fun _ : ι => n) →+* (computable_with_exp_bound K fun _ : ι => n)[X]) (v θ) = X :=
      (MvPolynomial.aeval_X _ _).trans (ite_eq_left_iff.2 fun h' => (h' rfl).elim)
    rw [Polynomial.hom_eval₂, hφ, ← Polynomial.eval₂_map, hX, Polynomial.eval₂_C_X]
  have kernel_nonzero : W.eval₂ h (v θ) ≠ 0 := fun h0 => (hW.map h).ne_zero (by rw [← hQ, h0, map_zero])
  have homogeneous_form_eval_diophantine_approximation_main_2 : (ev K (fun _ : ι => n) x : computable_with_exp_bound K (fun _ : ι => n) →+* Ω) (W.eval₂ h (v θ)) =
      W.eval₂ (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (algebraMap K Ω ∘ c) fun l => (x (e l)).coeff 0) ((x θ).coeff 0) := by
    rw [Polynomial.hom_eval₂]
    congr 1
    · refine MvPolynomial.ringHom_ext (fun _ => by simp [h, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous]) fun i => ?_
      rcases i with g | l
      · simp [h, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous, ev]
      · simp only [h, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous, RingHom.coe_comp, Function.comp_apply,
          MvPolynomial.coe_eval₂Hom,
          MvPolynomial.eval₂_X, Sum.elim_inr, v]
        exact MvPolynomial.aeval_X _ _
    · exact MvPolynomial.aeval_X _ _
  rw [← homogeneous_form_eval_diophantine_approximation_main_2]
  exact (map_ne_zero_iff _ hx).2 kernel_nonzero

def witt_var_option_extend {ζ : Type} (n : ℕ) (v : tree_node_tree_pullback_submodule fun _ : ζ => n) : tree_node_tree_pullback_submodule fun _ : Option ζ => n :=
  ⟨(some v.1.1, v.1.2), v.2⟩

private theorem witt_rename_injective {ζ : Type} (n : ℕ) : Function.Injective (witt_var_option_extend (ζ := ζ) n) := by
  rintro ⟨⟨a, j⟩, ha⟩ ⟨⟨b, l⟩, hb⟩ h
  cases h
  rfl

theorem witt_rename_preserves_norm_ball (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ζ : Type} {n : ℕ}
    {k : ℝ} {R : computable_with_exp_bound K fun _ : ζ => n} (hR : R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k) :
    MvPolynomial.rename (witt_var_option_extend n) R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k := by
  classical
  refine mem_closed_sublevel_iff.2 fun b hb => ?_
  rw [MvPolynomial.support_rename_of_injective (witt_rename_injective n), Finset.mem_image] at hb
  obtain ⟨a, ha, rfl⟩ := hb
  refine le_of_eq_of_le ?_ (mem_closed_sublevel_iff.1 hR a ha)
  rw [field_extension_degree, field_extension_degree, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index_inj (witt_rename_injective n)]
  rfl

private theorem p_pow_n_minus_one_times_ratio (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n) :
    ((p ^ (n - 1) : ℕ) : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [Nat.cast_pow, ← mul_div_assoc, ← pow_succ, Nat.sub_add_cancel hn, div_self (pow_ne_zero _ hp)]

theorem witt_variable_in_norm_ball (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ζ : Type} {n : ℕ}
    (hn : 0 < n) (w : ζ) :
    (MvPolynomial.X ⟨(w, 0), hn⟩ : computable_with_exp_bound K fun _ : ζ => n) ^ p ^ (n - 1) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 1 := by
  have h := pow_mem_valuation_set_graded_ideal_witt_constructions_2 (monomial_in_weighted_set_height_and_lattice_definitions p K (⟨(w, 0), hn⟩ : tree_node_tree_pullback_submodule fun _ : ζ => n)) (p ^ (n - 1))
  simp only [monomial_weight, zero_add, pow_one] at h
  rwa [p_pow_n_minus_one_times_ratio p hn] at h

theorem witt_coeff_zero_nonzero_preserved (p : ℕ) [Fact p.Prime] {Ω : Type} [Field Ω] {N : ℕ}
    (ε : Fin N → WittVector p Ω) (h0 : ∀ i, (ε i).coeff 0 ≠ 0)
    (hinj : Function.Injective fun i => (ε i).coeff 0) (i : Fin N) :
    (derivative_product_eval_times_element ε i).coeff 0 ≠ 0 := by
  have e : (derivative_product_eval_times_element ε i).coeff 0 =
      (derivative (∏ j, (X - C ((ε j).coeff 0)))).eval ((ε i).coeff 0) * (ε i).coeff 0 := by
    change WittVector.constantCoeff (derivative_product_eval_times_element ε i) = _
    rw [derivative_product_eval_times_element, map_mul, ← Polynomial.eval₂_hom, ← Polynomial.eval_map,
      ← Polynomial.derivative_map]
    simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    rfl
  rw [e]
  refine mul_ne_zero ((Polynomial.separable_prod_X_sub_C_iff.2 hinj).eval₂_derivative_ne_zero
    (RingHom.id Ω) ?_) (h0 i)
  change (∏ j, (X - C ((ε j).coeff 0))).eval ((ε i).coeff 0) = 0
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

theorem main_bounding_existence (N M n k : ℕ) (hn : 0 < n) :
    ∃ E k' : ℕ, 0 < E ∧ k ≤ k' ∧ ∀ (γ σ ν ζ φ : Type) (𝒜 : auxiliary_polynomial_data_multivariate_polynomial_homogeneous γ (σ ⊕ ν) ζ φ)
      (I : Ideal (MvPolynomial γ ℤ)) τ ℬ, 𝒜.W.natDegree = N →
      (∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M) → 𝒜.separable_root_condition_separable_witt_p_adic_height I → power_sum_identity_valuation_filtration_witt_vectors E τ →
      witt_auxiliary_structure 𝒜 M τ ℬ → ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) f Q₀,
      ideal_vanishes_at_point_multivariate_polynomial_homogeneous I c → witt_bounded_solution_property 𝒜 p n k c f Q₀ →
      ∃ R' ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k', ℬ.witte_vector_evaluation_identity p n c f Q₀ R' := by
  obtain ⟨E, k₁, hE, trace⟩ := main_existence_bound_theorem_valuation_filtration_witt_vectors N M n (k + 1) hn
  refine ⟨E, max k (k₁ + 1), hE, le_max_left _ _, ?_⟩
  intro γ σ ν ζ φ 𝒜 I τ ℬ hN hM cylinder_indicator hτ hℬ p _ c f Q₀ hc fibre
  subst hN
  refine eval_map_with_constants γ σ (Option ν) _ φ ℬ p n c f Q₀ ((max k (k₁ + 1) : ℕ) : ℝ) hn hℬ.trivial ?_
  intro Ω _ _ _ x β combined_structural_conditions_analytic_coordinate_subalgebra c' hinj hD h_combined_conditions hβ
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω).injective p
  obtain ⟨u, hu, h_dual_deriv, hf⟩ :=
    hℬ.values (WittVector p Ω) c' x (WittVector.isUnit_of_coeff_zero_ne_zero _ hD)
  obtain ⟨h_lattice_mem, h_hf, h_factorization_2⟩ := hf f
  obtain ⟨h_analytic_coord_2, h_structural, h_analytic_coord, obtained_fourth⟩ := h_factorization_2 combined_structural_conditions_analytic_coordinate_subalgebra h_combined_conditions
  let cc : WittVector p Ω →+* Ω := WittVector.constantCoeff
  let x' : witt_vector_family p (σ ⊕ ν) Ω := x ∘ Sum.map id some
  let χ := mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' x'
  let ϑ := x (.inr none)
  have h_pos_zero_two : cc.comp χ = mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (cc ∘ c') (cc ∘ x') := aeval_comp_rename_x cc c' x'
  have hc0 : ideal_vanishes_at_point_multivariate_polynomial_homogeneous I (cc ∘ c') :=
    avoid_ideal_preserved_under_map (cc.comp (WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω))) hc
  have hD0 : cc (χ 𝒜.D) ≠ 0 := (h_dual_deriv.map cc).ne_zero
  have hsep : ((𝒜.W.map χ).map cc).Separable := by
    rw [Polynomial.map_map, h_pos_zero_two, Polynomial.separable_def]
    refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed Ω Ω _ _).2 fun a => ?_
    rw [Polynomial.coe_aeval_eq_eval, Polynomial.derivative_map, Polynomial.eval_map,
      Polynomial.eval_map]
    by_contra! h
    exact cylinder_indicator Ω (cc ∘ c') (cc ∘ x') a hc0 (by rwa [← h_pos_zero_two]) h.1 h.2
  obtain ⟨witt_vector_root_data, h_root_exist, h_witt_vector_root⟩ := monic_witt_poly_splits_with_distinct_roots_proof p Ω (𝒜.W.map χ) (𝒜.monic.map χ) hsep
  have total_coeff_degree : (𝒜.W.map χ).natDegree = 𝒜.W.natDegree := 𝒜.monic.natDegree_map χ
  set Θ : Fin 𝒜.W.natDegree → WittVector p Ω := fun i => witt_vector_root_data (finCongr total_coeff_degree.symm i)
  have hW : 𝒜.W.map χ = ∏ i, (X - C (Θ i)) :=
    h_root_exist.trans (Fintype.prod_equiv (finCongr total_coeff_degree) _ _ fun i => rfl)
  have cc_injective : Function.Injective fun i => cc (Θ i) := h_witt_vector_root.comp (finCongr total_coeff_degree.symm).injective
  have hu0 : cc u ≠ 0 := fun h0 => by simpa [h0] using congrArg cc hu
  have eval_nonzero : cc ((𝒜.W.map χ).eval ϑ) ≠ 0 := by
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, h_pos_zero_two,
      show cc ∘ c' = algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω ∘ fun g => (c g).coeff 0 from
        funext fun g => WittVector.map_coeff _ _ _]
    exact monic_poly_eval_nonzero_coeff p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) hn x hinj (Sum.map id some) (.inr none)
      (by rintro (l | l) <;> simp) (fun g => (c g).coeff 0) 𝒜.W 𝒜.monic
  have h_cc_nonzero : cc ((∏ i, (X - C (Θ i))).eval ϑ * u) ≠ 0 := by
    rw [← hW, map_mul]
    exact mul_ne_zero eval_nonzero hu0
  obtain ⟨hε, h_deg, exp_nilpotent_intertiner⟩ := multivariate_polynomial_homogeneous.hasse_derivative_coefficient_identities.truncated_statement_hasse_derivative_coefficient_identities Θ ϑ u (by rwa [← hW])
    fun h0 => h_cc_nonzero (by rw [h0, map_zero])
  set ε : Fin 𝒜.W.natDegree → WittVector p Ω :=
    fun i => (∏ j ∈ Finset.univ.erase i, (ϑ - Θ j)) * u
  have hε0 : ∀ i, cc (ε i) ≠ 0 := fun i h0 => h_cc_nonzero (by rw [← hε i, map_mul, h0, zero_mul])
  have h_cc_injective : Function.Injective fun i => cc (ε i) := by
    intro i j hij
    have hi := congrArg cc (hε i)
    have hj := congrArg cc (hε j)
    rw [map_mul, map_sub] at hi hj
    dsimp only at hij
    exact cc_injective (sub_right_inj.1 (mul_left_cancel₀ (hε0 i) (by rw [hi, hij, hj])))
  rw [hW] at h_analytic_coord_2 h_structural h_analytic_coord
  have coeff_product_eq : ∀ j : Fin 𝒜.W.natDegree, (∏ i, (X - C (ε i))).coeff j = combined_structural_conditions_analytic_coordinate_subalgebra (.inl j) :=
    fun j => (h_deg j j.2).trans (h_analytic_coord_2 j).symm
  obtain ⟨R, h_intro_var_17, hR⟩ := fibre Ω x' hD0
  set valuation_finsupp_type := h_dual_deriv.unit
  set unit_val_x := h_lattice_mem.unit
  have h_etale_chart : (valuation_finsupp_type : WittVector p Ω) = χ 𝒜.D := h_dual_deriv.unit_spec
  have h_unit_def : (unit_val_x : WittVector p Ω) = ((𝒜.β f).map χ).eval ϑ := h_lattice_mem.unit_spec
  set is_integer_matrix_integer_matrix_properties : Fin 𝒜.W.natDegree → witt_vector_family p ζ Ω := fun i w => ↑valuation_finsupp_type⁻¹ * ((𝒜.z f w).map χ).eval (Θ i)
  set Z' : Fin 𝒜.W.natDegree → Option ζ → WittVector p Ω :=
    fun i o => o.elim (↑unit_val_x⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) (is_integer_matrix_integer_matrix_properties i)
  have bounded_integral_power_and_root : ∀ i, polynomial_eval_via_hom c' x' (Θ i) 𝒜.W = 0 := fun i => by
    rw [polynomial_eval_via_hom, ← Polynomial.eval_map, hW, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have h_char_eval : ∀ i w, χ 𝒜.D * is_integer_matrix_integer_matrix_properties i w = polynomial_eval_via_hom c' x' (Θ i) (𝒜.z f w) := fun i w => by
    rw [← h_etale_chart, Units.mul_inv_cancel_left, Polynomial.eval_map]
    rfl
  have theta_matrix_eq : ∀ i, χ 𝒜.D * (↑valuation_finsupp_type⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) = polynomial_eval_via_hom c' x' (Θ i) (𝒜.β
      f) :=
    fun i => by
      rw [← h_etale_chart, Units.mul_inv_cancel_left, Polynomial.eval_map]
      rfl
  have hβ' : β = ↑valuation_finsupp_type⁻¹ * ↑unit_val_x := by
    have := h_hf β hβ
    rw [← h_etale_chart, ← h_unit_def] at this
    rw [← this, Units.inv_mul_cancel_left]
  have beta_ne_zero : cc β ≠ 0 := by rw [hβ']; exact ((valuation_finsupp_type⁻¹ * unit_val_x).isUnit.map cc).ne_zero
  have cc_eval_eq : ∀ i, cc (↑valuation_finsupp_type⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) = cc (Z' i none) * cc β := fun i => by
    rw [← map_mul, hβ']
    refine congrArg cc ?_
    change _ = (↑unit_val_x⁻¹ * ((𝒜.β f).map χ).eval (Θ i) : WittVector p Ω) * _
    rw [eq_comm, mul_comm, mul_assoc, Units.mul_inv_cancel_left]
  set R' : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Option ζ => n) :=
    MvPolynomial.rename (witt_var_option_extend n) R * MvPolynomial.X ⟨(none, 0), hn⟩ ^ p ^ (n - 1)
  have weight_le_one_2 : R' ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((k + 1 : ℕ) : ℝ) := by
    push_cast
    exact mul_mem_valuation_set_graded_ideal_witt_constructions_2 (witt_rename_preserves_norm_ball p _ h_intro_var_17) (witt_variable_in_norm_ball p _ hn none)
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ i, ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Option ζ => n) (Z' i) R' =
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (is_integer_matrix_integer_matrix_properties i) R * cc (Z' i none) ^ p ^ (n - 1) := fun i => by
    rw [map_mul, map_pow]
    congr 1
    · exact MvPolynomial.aeval_rename _ _ _
    · exact congrArg (· ^ p ^ (n - 1)) (MvPolynomial.aeval_X _ _)
  have hy : ∀ i, ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => x (.inl l)) Q₀ * (cc β ^ p ^ (n - 1))⁻¹ =
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Option ζ => n) (Z' i) R' := fun i => by
    have h_ev_eq_2 : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => x (.inl l)) Q₀ =
        cc (↑valuation_finsupp_type⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) ^ p ^ (n - 1) * ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (is_integer_matrix_integer_matrix_properties i) R :=
      hR (Θ i) _ (is_integer_matrix_integer_matrix_properties i) (bounded_integral_power_and_root i) (h_char_eval i) (theta_matrix_eq i)
    rw [homogeneous_form_eval_diophantine_approximation_main_2, h_ev_eq_2, cc_eval_eq i, mul_pow, mul_right_comm (_ ^ _) (cc β ^ _),
      mul_inv_cancel_right₀ (pow_ne_zero _ beta_ne_zero), mul_comm]
  have h_eps_expansion : ∀ i w, ε i ^ M * Z' i w = ∑ j, combined_structural_conditions_analytic_coordinate_subalgebra (.inr (.inl (w, j))) * ε i ^ (M - j) := by
    rintro i (_ | w)
    · exact multivariate_polynomial_homogeneous.hasse_derivative_coefficient_identities.unit_scaled_polynomial_coefficient_identity unit_val_x (ε i) _ _ _
        (exp_nilpotent_intertiner M ((𝒜.β f).map χ) i (Polynomial.natDegree_map_le.trans (hM f).1)) h_analytic_coord
    · exact multivariate_polynomial_homogeneous.hasse_derivative_coefficient_identities.unit_scaled_polynomial_coefficient_identity valuation_finsupp_type (ε i) _ _ _
        (exp_nilpotent_intertiner M ((𝒜.z f w).map χ) i (Polynomial.natDegree_map_le.trans ((hM f).2 w))) (h_structural w)
  have key := trace p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (Option ζ) Ω combined_structural_conditions_analytic_coordinate_subalgebra ε Z' (fun w j => .inr (.inl (w, j))) R' _
    (witt_coeff_zero_nonzero_preserved p ε hε0 h_cc_injective) (fun j hj => ⟨.inl ⟨j, hj⟩, coeff_product_eq ⟨j, hj⟩⟩)
    h_eps_expansion weight_le_one_2 hy
  have hTU : cc (∑ i, derivative_product_eval_times_element ε i ^ E) * cc (combined_structural_conditions_analytic_coordinate_subalgebra (.inr (.inr ()))) = 1 := by
    rw [← map_mul, ← hτ (WittVector p Ω) ε, funext coeff_product_eq, obtained_fourth, map_one]
  have hU : cc (combined_structural_conditions_analytic_coordinate_subalgebra (.inr (.inr ()))) ^ p ^ (n - 1) ∈ witt_vector_weight_submodule p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n combined_structural_conditions_analytic_coordinate_subalgebra 1 := by
    have := pow_mem_valuation_valuation_filtration_witt_vectors
      (one_in_finite_support_ideal (p := p) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n combined_structural_conditions_analytic_coordinate_subalgebra (.inr (.inr ())) 0 hn) (p ^ (n - 1))
    rwa [one_mul, zero_add, pow_one, p_pow_n_minus_one_times_ratio p hn] at this
  refine ⟨_, valuation_monotone_witt_vector_valuation_filtration_2 p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n combined_structural_conditions_analytic_coordinate_subalgebra ?_ (mul_mem_valuation hU key), ?_⟩
  · push_cast
    linarith [le_max_right (k : ℝ) (k₁ + 1)]
  · change _ = cc β ^ p ^ (n - 1) * (cc (combined_structural_conditions_analytic_coordinate_subalgebra (.inr (.inr ()))) ^ p ^ (n - 1) *
      (cc (∑ i, derivative_product_eval_times_element ε i ^ E) ^ p ^ (n - 1) * _))
    rw [← mul_assoc (cc (combined_structural_conditions_analytic_coordinate_subalgebra _) ^ _), ← mul_pow, mul_comm (cc (combined_structural_conditions_analytic_coordinate_subalgebra _)), hTU, one_pow, one_mul,
      mul_comm _ (cc β ^ p ^ (n - 1))⁻¹, mul_inv_cancel_left₀ (pow_ne_zero _ beta_ne_zero)]

end multivariate_polynomial_homogeneous.valuation_filtration_witt_vectors
