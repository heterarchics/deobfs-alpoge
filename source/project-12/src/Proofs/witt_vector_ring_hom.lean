module
public import Proofs.witt_filtration_axioms
public import Proofs.weight_submodule_monotone

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions Polynomial

variable {γ ι : Type}

theorem witt_poly_map_commutes_witt_vector_valuation_filtration_2 {S T : Type} [CommRing S] [CommRing T] (f : S →+* T) (c : γ → S) (x : ι → S) :
    f.comp (ring_hom_from_pq c x) = ring_hom_from_pq (f ∘ c) (f ∘ x) :=
  MvPolynomial.ringHom_ext (fun _ => by simp [ring_hom_from_pq]) fun i => by cases i <;> simp [ring_hom_from_pq]

theorem ideal_specialization_preserved_under_ring_hom {S T : Type} [CommRing S] [CommRing T] (f : S →+* T) {I : Ideal (MvPolynomial γ ℤ)}
    {c : γ → S} (h : ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I c) : ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I (f ∘ c) := by
  have e : ∀ g : MvPolynomial γ ℤ, MvPolynomial.aeval (f ∘ c) g = f (MvPolynomial.aeval c g) := fun g => by
    induction g using MvPolynomial.induction_on with
    | C a => simp
    | add a b ha hb => simp [ha, hb]
    | mul_X a i ha => simp [ha]
  exact fun g hg => by rw [e, h g hg, map_zero]

theorem monic_poly_eval_nonzero (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {Ω : Type} [Field Ω] [Algebra K Ω]
    {n : ℕ} (hn : 0 < n) (x : main_hypothesis_structure_valuation_geometric_conditions_2 p ι Ω) (hx : Function.Injective (ev K (fun _ : ι => n) x)) {κ : Type}
    (e : κ → ι) (θ : ι) (he : ∀ l, e l ≠ θ) (c : γ → K) (W : Polynomial (MvPolynomial (γ ⊕ κ) ℤ))
    (hW : W.Monic) :
    W.eval₂ (ring_hom_from_pq (algebraMap K Ω ∘ c) fun l => (x (e l)).coeff 0) ((x θ).coeff 0) ≠ 0 := by
  classical
  let v : ι → computable_with_exp_bound K fun _ : ι => n := fun l => MvPolynomial.X ⟨(l, 0), hn⟩
  let h : MvPolynomial (γ ⊕ κ) ℤ →+* computable_with_exp_bound K fun _ : ι => n := ring_hom_from_pq (MvPolynomial.C ∘ c) (v ∘ e)
  let φ : computable_with_exp_bound K (fun _ : ι => n) →ₐ[K] Polynomial (computable_with_exp_bound K fun _ : ι => n) :=
    MvPolynomial.aeval fun w => if w = ⟨(θ, 0), hn⟩ then X else C (MvPolynomial.X w)
  have hφ : (φ : computable_with_exp_bound K (fun _ : ι => n) →+* Polynomial (computable_with_exp_bound K fun _ : ι => n)).comp h = C.comp h := by
    refine MvPolynomial.ringHom_ext (fun _ => by simp [h, ring_hom_from_pq]) fun i => ?_
    rcases i with g | l
    · simp [h, ring_hom_from_pq, φ]
    · have kernel_nonzero_3 : (⟨(e l, 0), hn⟩ : tree_node_tree_pullback_submodule fun _ : ι => n) ≠ ⟨(θ, 0), hn⟩ := fun h' =>
        he l (congrArg (fun w : tree_node_tree_pullback_submodule fun _ : ι => n => w.1.1) h')
      simp only [h, ring_hom_from_pq, RingHom.coe_comp, Function.comp_apply, MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_X, Sum.elim_inr, v]
      exact (MvPolynomial.aeval_X _ _).trans (if_neg kernel_nonzero_3)
  have hQ : (φ : computable_with_exp_bound K (fun _ : ι => n) →+* Polynomial (computable_with_exp_bound K fun _ : ι => n)) (W.eval₂ h (v θ)) = W.map h := by
    rw [Polynomial.hom_eval₂, hφ, ← Polynomial.eval₂_map]
    have hX : (φ : computable_with_exp_bound K (fun _ : ι => n) →+* Polynomial (computable_with_exp_bound K fun _ : ι => n)) (v θ) = X :=
      (MvPolynomial.aeval_X _ _).trans (if_pos rfl)
    rw [hX, Polynomial.eval₂_C_X]
  have kernel_nonzero_3 : W.eval₂ h (v θ) ≠ 0 := fun h0 => (hW.map h).ne_zero (by rw [← hQ, h0, map_zero])
  have homogeneous_form_eval_diophantine_approximation_main_2 : (ev K (fun _ : ι => n) x : computable_with_exp_bound K (fun _ : ι => n) →+* Ω) (W.eval₂ h (v θ)) =
      W.eval₂ (ring_hom_from_pq (algebraMap K Ω ∘ c) fun l => (x (e l)).coeff 0) ((x θ).coeff 0) := by
    rw [Polynomial.hom_eval₂]
    congr 1
    · refine MvPolynomial.ringHom_ext (fun _ => by simp [h, ring_hom_from_pq]) fun i => ?_
      rcases i with g | l
      · simp [h, ring_hom_from_pq, ev]
      · simp only [h, ring_hom_from_pq, RingHom.coe_comp, Function.comp_apply, MvPolynomial.coe_eval₂Hom,
          MvPolynomial.eval₂_X, Sum.elim_inr, v]
        exact MvPolynomial.aeval_X _ _
    · exact MvPolynomial.aeval_X _ _
  rw [← homogeneous_form_eval_diophantine_approximation_main_2]
  exact (map_ne_zero_iff _ hx).2 kernel_nonzero_3

def witt_var_option_extend {ζ : Type} (n : ℕ) (v : tree_node_tree_pullback_submodule fun _ : ζ => n) : tree_node_tree_pullback_submodule fun _ : Option ζ => n :=
  ⟨(some v.1.1, v.1.2), v.2⟩

theorem witt_var_option_extend_injective {ζ : Type} (n : ℕ) : Function.Injective (witt_var_option_extend (ζ := ζ) n) := by
  rintro ⟨⟨a, j⟩, ha⟩ ⟨⟨b, l⟩, hb⟩ h
  simp only [witt_var_option_extend, Subtype.mk.injEq, Prod.mk.injEq, Option.some.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

theorem rename_preserves_witt_set (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ζ : Type} {n : ℕ} {k : ℝ}
    {R : computable_with_exp_bound K fun _ : ζ => n} (hR : R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k) : MvPolynomial.rename (witt_var_option_extend n) R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k := by
  classical
  refine mem_closed_sublevel_iff.2 fun b hb => ?_
  rw [MvPolynomial.support_rename_of_injective (witt_var_option_extend_injective n), Finset.mem_image] at hb
  obtain ⟨a, ha, rfl⟩ := hb
  refine le_of_eq_of_le ?_ (mem_closed_sublevel_iff.1 hR a ha)
  rw [dual_vector_sum_formula, dual_vector_sum_formula, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index_inj (witt_var_option_extend_injective n)]
  rfl

theorem prime_power_ratio_one (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n) :
    ((p ^ (n - 1) : ℕ) : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [Nat.cast_pow, ← mul_div_assoc, ← pow_succ, Nat.sub_add_cancel hn, div_self (pow_ne_zero _ hp)]

theorem witt_variable_power_in_set (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ζ : Type} {n : ℕ} (hn : 0 < n) (w : ζ) :
    (MvPolynomial.X ⟨(w, 0), hn⟩ : computable_with_exp_bound K fun _ : ζ => n) ^ p ^ (n - 1) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 1 := by
  have h1 : (MvPolynomial.X ⟨(w, 0), hn⟩ : computable_with_exp_bound K fun _ : ζ => n) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 ((p : ℝ) / (p : ℝ) ^ n) := by
    refine mem_closed_sublevel_iff.2 fun a ha => le_of_eq ?_
    rw [mem_valuation_set_iff_val_eq.1 (weight_submodule_polynomial_decomposition.variable_in_valuation_module (p := p) (K := K) 1 ⟨(w, 0), hn⟩) a ha]
    simp [monomial_weight]
  have := pow_mem_valuation_set_graded_ideal_witt_constructions_2 h1 (p ^ (n - 1))
  rwa [prime_power_ratio_one p hn] at this

theorem witt_power_scales_parameter (f_is_additive : witt_filtration_axioms_witt_vector_valuation_filtration_2) (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) {a : ℝ} {s : S}
    (hs : s ∈ witt_filter_submodule p K n x a) (m : ℕ) : s ^ m ∈ witt_filter_submodule p K n x (m * a) := by
  obtain ⟨-, h1, hmul, -⟩ := f_is_additive p K n η S x
  induction m with
  | zero => simpa using h1
  | succ m ih =>
    have := hmul _ _ _ _ ih hs
    rwa [pow_succ, show ((m + 1 : ℕ) : ℝ) * a = m * a + a by push_cast; ring]

theorem unit_scaled_polynomial_identity {S : Type} [CommRing S] {M : ℕ} (v : Sˣ) (ε A : S) (B Z : Fin (M + 1) → S)
    (hA : ε ^ M * A = ∑ j, B j * ε ^ (M - j)) (morphism_evaluation_at_points : ∀ j, (v : S) * Z j = B j) :
    ε ^ M * (↑v⁻¹ * A) = ∑ j, Z j * ε ^ (M - j) := by
  have e : ∀ j, Z j = ↑v⁻¹ * B j := fun j => by rw [← morphism_evaluation_at_points j, Units.inv_mul_cancel_left]
  simp_rw [e, mul_assoc, ← Finset.mul_sum, ← hA]
  ring

theorem witt_coeff_zero_nonzero_injective (p : ℕ) [Fact p.Prime] {Ω : Type} [Field Ω] {N : ℕ} (ε : Fin N → WittVector p Ω)
    (h0 : ∀ i, (ε i).coeff 0 ≠ 0) (hinj : Function.Injective fun i => (ε i).coeff 0) (i : Fin N) :
    (action_2 ε i).coeff 0 ≠ 0 := by
  have hm : (∏ j, (X - C (ε j))).map (WittVector.constantCoeff : WittVector p Ω →+* Ω) =
      ∏ j, (X - C ((ε j).coeff 0)) := by
    simp [Polynomial.map_prod]
  have e : (action_2 ε i).coeff 0 =
      (derivative (∏ j, (X - C ((ε j).coeff 0)))).eval ((ε i).coeff 0) * (ε i).coeff 0 := by
    change WittVector.constantCoeff (action_2 ε i) = _
    rw [action_2, map_mul, ← Polynomial.eval₂_hom, ← Polynomial.eval_map, ← Polynomial.derivative_map, hm]
    rfl
  rw [e]
  refine mul_ne_zero ?_ (h0 i)
  refine (Polynomial.separable_prod_X_sub_C_iff.2 hinj).eval₂_derivative_ne_zero (RingHom.id Ω) ?_
  change (∏ j, (X - C ((ε j).coeff 0))).eval ((ε i).coeff 0) = 0
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

theorem main_implication_chain_two_witt_vector_valuation_filtration_2 : main_implication_chain_2_witt_vector_valuation_filtration_2 := by
  intro f_is_additive trace expansion witt_vector_root_existence_witt_vector_valuation_filtration_2_3 lifted_polynomial N M n k hn
  obtain ⟨E, k₁, hE, tr⟩ := trace N M n (k + 1) hn
  refine ⟨E, max k (k₁ + 1), hE, le_max_left _ _, ?_⟩
  intro γ σ ν ζ φ 𝒜 I τ ℬ hN hM cylinder_indicator hτ hℬ p _ c f Q₀ hc fibre
  subst hN
  refine lifted_polynomial γ σ (Option ν) (Base 𝒜.W.natDegree M ζ) φ ℬ p n c f Q₀ ((max k (k₁ + 1) : ℕ) : ℝ) hn
    hℬ.trivial ?_
  intro Ω _ _ _ x β combined_structural_conditions_analytic_coordinate_subalgebra c' hinj hD h_combined_conditions hβ
  haveI : CharP Ω p := charP_of_injective_algebraMap (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω).injective p
  have hunit : IsUnit (ring_hom_from_pq c' x ℬ.D) := WittVector.isUnit_of_coeff_zero_ne_zero _ hD
  obtain ⟨u, hu, h_dual_deriv_2, hf⟩ := hℬ.values (WittVector p Ω) c' x hunit
  obtain ⟨h_lattice_mem, h_hf, h_factorization_3⟩ := hf f
  obtain ⟨h_analytic_coord_2, h_structural, h_analytic_coord, obtained_fourth⟩ := h_factorization_3 combined_structural_conditions_analytic_coordinate_subalgebra h_combined_conditions
  set cc : WittVector p Ω →+* Ω := WittVector.constantCoeff with hcc
  set x' : main_hypothesis_structure_valuation_geometric_conditions_2 p (σ ⊕ ν) Ω := x ∘ Sum.map id some with hx'
  set χ := ring_hom_from_pq c' x' with hχ
  set ϑ := x (.inr none) with h_threshold_pos
  have h_pos_zero_two : cc.comp χ = ring_hom_from_pq (cc ∘ c') (cc ∘ x') := witt_poly_map_commutes_witt_vector_valuation_filtration_2 cc c' x'
  have hc0 : ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I (cc ∘ c') :=
    ideal_specialization_preserved_under_ring_hom (cc.comp (WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω))) hc
  have hD0 : cc (χ 𝒜.D) ≠ 0 := (h_dual_deriv_2.map cc).ne_zero
  have hsep : ((𝒜.W.map χ).map cc).Separable := by
    rw [Polynomial.map_map, h_pos_zero_two, Polynomial.separable_def]
    refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed Ω Ω _ _).2 fun a => ?_
    rw [Polynomial.coe_aeval_eq_eval, Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval_map]
    by_contra! h
    have h_eval_ne_zero : ring_hom_from_pq (cc ∘ c') (cc ∘ x') 𝒜.D ≠ 0 := by rw [← h_pos_zero_two]; exact hD0
    exact cylinder_indicator Ω (cc ∘ c') (cc ∘ x') a hc0 h_eval_ne_zero h.1 h.2
  obtain ⟨witt_vector_root_data, h_root_exist, h_witt_vector_root⟩ := witt_vector_root_existence_witt_vector_valuation_filtration_2_3 p Ω (𝒜.W.map χ) (𝒜.monic.map χ) hsep
  have total_coeff_degree : (𝒜.W.map χ).natDegree = 𝒜.W.natDegree := 𝒜.monic.natDegree_map χ
  set Θ : Fin 𝒜.W.natDegree → WittVector p Ω := fun i => witt_vector_root_data (finCongr total_coeff_degree.symm i) with hΘ
  have hW : 𝒜.W.map χ = ∏ i, (X - C (Θ i)) :=
    h_root_exist.trans (Fintype.prod_equiv (finCongr total_coeff_degree) _ _ fun i => rfl)
  have cc_injective : Function.Injective fun i => cc (Θ i) := h_witt_vector_root.comp (finCongr total_coeff_degree.symm).injective
  have hu0 : cc u ≠ 0 := fun h0 => by
    have := congrArg cc hu
    rw [map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  have eval_nonzero_2 : cc ((𝒜.W.map χ).eval ϑ) ≠ 0 := by
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, h_pos_zero_two]
    have e1 : cc ∘ c' = algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω ∘ fun g => (c g).coeff 0 :=
      funext fun g => WittVector.map_coeff _ _ _
    rw [e1]
    exact monic_poly_eval_nonzero p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) hn x hinj (Sum.map id some) (.inr none)
      (by rintro (l | l) <;> simp) (fun g => (c g).coeff 0) 𝒜.W 𝒜.monic
  have h_cc_nonzero : cc ((∏ i, (X - C (Θ i))).eval ϑ * u) ≠ 0 := by
    rw [← hW, map_mul]
    exact mul_ne_zero eval_nonzero_2 hu0
  have hu' : u * (derivative (∏ i, (X - C (Θ i)))).eval ϑ = 1 := by rw [← hW]; exact hu
  obtain ⟨hε, h_deg, exp_nilpotent_intertiner⟩ := expansion (WittVector p Ω) 𝒜.W.natDegree Θ ϑ u hu'
    fun h0 => h_cc_nonzero (by rw [h0, map_zero])
  set ε : Fin 𝒜.W.natDegree → WittVector p Ω := fun i => (∏ j ∈ Finset.univ.erase i, (ϑ - Θ j)) * u with set_eps
  have hε0 : ∀ i, cc (ε i) ≠ 0 := fun i h0 => h_cc_nonzero (by rw [← hε i, map_mul, h0, zero_mul])
  have h_cc_injective : Function.Injective fun i => cc (ε i) := by
    intro i j hij
    have hi := congrArg cc (hε i)
    have hj := congrArg cc (hε j)
    rw [map_mul, map_sub] at hi hj
    dsimp only at hij
    have : cc ϑ - cc (Θ i) = cc ϑ - cc (Θ j) := mul_left_cancel₀ (hε0 i) (by rw [hi, hij, hj])
    exact cc_injective (sub_right_inj.1 this)
  have hwt : ∀ i, (action_2 ε i).coeff 0 ≠ 0 := witt_coeff_zero_nonzero_injective p ε hε0 h_cc_injective
  rw [hW] at h_analytic_coord_2 h_structural h_analytic_coord
  have coeff_product_eq : ∀ j : Fin 𝒜.W.natDegree, (∏ i, (X - C (ε i))).coeff j = combined_structural_conditions_analytic_coordinate_subalgebra (.inl j) := fun j =>
    (h_deg j j.2).trans (h_analytic_coord_2 j).symm
  have rep_zero_witness : (ring_hom_from_pq c' x' 𝒜.D).coeff 0 ≠ 0 := hD0
  obtain ⟨R, h_intro_var_25, hR⟩ := fibre Ω x' rep_zero_witness
  set derivation_structure_standard_etale_charts := h_dual_deriv_2.unit with h_etale_chart
  set unit_val_x := h_lattice_mem.unit with h_unit_def
  have h_witt_vector_eq : (derivation_structure_standard_etale_charts : WittVector p Ω) = χ 𝒜.D := h_dual_deriv_2.unit_spec
  have unit_spec_eq : (unit_val_x : WittVector p Ω) = ((𝒜.β f).map χ).eval ϑ := h_lattice_mem.unit_spec
  set is_integer_matrix_integer_matrix_properties : Fin 𝒜.W.natDegree → main_hypothesis_structure_valuation_geometric_conditions_2 p ζ Ω := fun i w => ↑derivation_structure_standard_etale_charts⁻¹ * ((𝒜.z f w).map χ).eval (Θ i) with h_is_integer_matrix
  set Z' : Fin 𝒜.W.natDegree → Option ζ → WittVector p Ω :=
    fun i o => o.elim (↑unit_val_x⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) (is_integer_matrix_integer_matrix_properties i) with h_fn
  have bounded_integral_power_and_root : ∀ i, poly_eval_via_split_hom c' x' (Θ i) 𝒜.W = 0 := fun i => by
    rw [poly_eval_via_split_hom, ← Polynomial.eval_map, hW, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have h_char_eval : ∀ i w, χ 𝒜.D * is_integer_matrix_integer_matrix_properties i w = poly_eval_via_split_hom c' x' (Θ i) (𝒜.z f w) := fun i w => by
    rw [← h_witt_vector_eq, h_is_integer_matrix]
    simp only [Units.mul_inv_cancel_left]
    rw [Polynomial.eval_map]
    rfl
  have theta_matrix_eq : ∀ i, χ 𝒜.D * (↑derivation_structure_standard_etale_charts⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) = poly_eval_via_split_hom c' x' (Θ i) (𝒜.β f) :=
    fun i => by
      rw [← h_witt_vector_eq, Units.mul_inv_cancel_left, Polynomial.eval_map]
      rfl
  have hβ' : β = ↑derivation_structure_standard_etale_charts⁻¹ * ↑unit_val_x := by
    have := h_hf β hβ
    rw [← h_witt_vector_eq, ← unit_spec_eq] at this
    rw [← this, Units.inv_mul_cancel_left]
  have beta_ne_zero : cc β ≠ 0 := by rw [hβ']; exact ((derivation_structure_standard_etale_charts⁻¹ * unit_val_x).isUnit.map cc).ne_zero
  have cc_eval_eq : ∀ i, cc (↑derivation_structure_standard_etale_charts⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) = cc (Z' i none) * cc β := fun i => by
    have e : (↑derivation_structure_standard_etale_charts⁻¹ * ((𝒜.β f).map χ).eval (Θ i) : WittVector p Ω) = Z' i none * β := by
      simp only [hβ', h_fn, Option.elim]
      calc (↑derivation_structure_standard_etale_charts⁻¹ * ((𝒜.β f).map χ).eval (Θ i) : WittVector p Ω)
          = ↑derivation_structure_standard_etale_charts⁻¹ * ((𝒜.β f).map χ).eval (Θ i) * (↑unit_val_x⁻¹ * ↑unit_val_x) := by rw [Units.inv_mul, mul_one]
        _ = _ := by ring
    rw [e, map_mul]
  set R' : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Option ζ => n) :=
    MvPolynomial.rename (witt_var_option_extend n) R * MvPolynomial.X ⟨(none, 0), hn⟩ ^ p ^ (n - 1) with hR'
  have weight_le_one_2 : R' ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((k + 1 : ℕ) : ℝ) := by
    push_cast
    exact mul_mem_valuation_set_graded_ideal_witt_constructions_2 (rename_preserves_witt_set p _ h_intro_var_25) (witt_variable_power_in_set p _ hn none)
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ i, ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Option ζ => n) (Z' i) R' =
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (is_integer_matrix_integer_matrix_properties i) R * cc (Z' i none) ^ p ^ (n - 1) := fun i => by
    rw [hR', map_mul, map_pow]
    congr 1
    · exact MvPolynomial.aeval_rename _ _ _
    · exact congrArg (· ^ p ^ (n - 1)) (MvPolynomial.aeval_X _ _)
  have h_ev_eq : ∀ i, ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => x (.inl l)) Q₀ =
      cc (↑derivation_structure_standard_etale_charts⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) ^ p ^ (n - 1) * ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (is_integer_matrix_integer_matrix_properties i) R := fun i => by
    have h3 := theta_matrix_eq i
    have h2 := h_char_eval i
    have h1 := bounded_integral_power_and_root i
    exact hR (Θ i) _ (is_integer_matrix_integer_matrix_properties i) h1 h2 h3
  have hy : ∀ i, ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => x (.inl l)) Q₀ * (cc β ^ p ^ (n - 1))⁻¹ =
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Option ζ => n) (Z' i) R' := fun i => by
    rw [homogeneous_form_eval_diophantine_approximation_main_2, h_ev_eq i, cc_eval_eq i, mul_pow]
    calc cc (Z' i none) ^ p ^ (n - 1) * cc β ^ p ^ (n - 1) * ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (is_integer_matrix_integer_matrix_properties i) R *
          (cc β ^ p ^ (n - 1))⁻¹
        = ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (is_integer_matrix_integer_matrix_properties i) R * cc (Z' i none) ^ p ^ (n - 1) *
          (cc β ^ p ^ (n - 1) * (cc β ^ p ^ (n - 1))⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero _ beta_ne_zero), mul_one]
  have h_eps_expansion : ∀ i w, ε i ^ M * Z' i w = ∑ j, combined_structural_conditions_analytic_coordinate_subalgebra (.inr (.inl (w, j))) * ε i ^ (M - j) := by
    intro i w
    cases w with
    | none =>
      exact unit_scaled_polynomial_identity unit_val_x (ε i) _ _ _
        (exp_nilpotent_intertiner M ((𝒜.β f).map χ) i (Polynomial.natDegree_map_le.trans (hM f).1)) h_analytic_coord
    | some w =>
      exact unit_scaled_polynomial_identity derivation_structure_standard_etale_charts (ε i) _ _ _
        (exp_nilpotent_intertiner M ((𝒜.z f w).map χ) i (Polynomial.natDegree_map_le.trans ((hM f).2 w))) (h_structural w)
  have key := tr p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Base 𝒜.W.natDegree M ζ) (Option ζ) Ω combined_structural_conditions_analytic_coordinate_subalgebra ε Z' (fun w j => .inr (.inl (w, j)))
    R' _ hwt (fun j hj => ⟨.inl ⟨j, hj⟩, coeff_product_eq ⟨j, hj⟩⟩) h_eps_expansion weight_le_one_2 hy
  have hTU : cc (∑ i, action_2 ε i ^ E) * cc (combined_structural_conditions_analytic_coordinate_subalgebra (.inr (.inr ()))) = 1 := by
    rw [← map_mul, ← hτ (WittVector p Ω) ε]
    have h_sum_elim_eq : (fun j : Fin 𝒜.W.natDegree => (∏ i, (X - C (ε i))).coeff j) = fun j => combined_structural_conditions_analytic_coordinate_subalgebra (.inl j) :=
      funext coeff_product_eq
    rw [h_sum_elim_eq, obtained_fourth, map_one]
  obtain ⟨mono, -, hmul, hgen, -⟩ := f_is_additive p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (Base 𝒜.W.natDegree M ζ) Ω combined_structural_conditions_analytic_coordinate_subalgebra
  have hU : cc (combined_structural_conditions_analytic_coordinate_subalgebra (.inr (.inr ()))) ^ p ^ (n - 1) ∈ witt_filter_submodule p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n combined_structural_conditions_analytic_coordinate_subalgebra 1 := by
    have h0 := hgen (.inr (.inr ())) 0 hn
    have := witt_power_scales_parameter f_is_additive p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n combined_structural_conditions_analytic_coordinate_subalgebra h0 (p ^ (n - 1))
    rwa [one_mul, zero_add, pow_one, prime_power_ratio_one p hn] at this
  refine ⟨cc (combined_structural_conditions_analytic_coordinate_subalgebra (.inr (.inr ()))) ^ p ^ (n - 1) * ((∑ i, action_2 ε i ^ E).coeff 0 ^ p ^ (n - 1) *
    (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => x (.inl l)) Q₀ * (cc β ^ p ^ (n - 1))⁻¹)), ?_, ?_⟩
  · refine mono ?_ (hmul _ _ _ _ hU key)
    rw [Nat.cast_max]
    push_cast
    linarith [le_max_right (k : ℝ) (k₁ + 1)]
  · change _ = cc β ^ p ^ (n - 1) * (cc (combined_structural_conditions_analytic_coordinate_subalgebra (.inr (.inr ()))) ^ p ^ (n - 1) *
      (cc (∑ i, action_2 ε i ^ E) ^ p ^ (n - 1) * _))
    symm
    calc cc β ^ p ^ (n - 1) * (cc (combined_structural_conditions_analytic_coordinate_subalgebra (.inr (.inr ()))) ^ p ^ (n - 1) *
          (cc (∑ i, action_2 ε i ^ E) ^ p ^ (n - 1) *
            (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => x (.inl l)) Q₀ * (cc β ^ p ^ (n - 1))⁻¹)))
        = (cc (∑ i, action_2 ε i ^ E) * cc (combined_structural_conditions_analytic_coordinate_subalgebra (.inr (.inr ())))) ^ p ^ (n - 1) *
          ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => x (.inl l)) Q₀ * (cc β ^ p ^ (n - 1) * (cc β ^ p ^ (n - 1))⁻¹) := by
          ring
      _ = _ := by rw [hTU, one_pow, one_mul, mul_inv_cancel₀ (pow_ne_zero _ beta_ne_zero), mul_one]

end bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization
