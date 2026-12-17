import Proofs.number_field_degree_bounds
import Proofs.filtration_ideal_frobenius
import Proofs.witt_vector_truncation_7
import Proofs.witt_vector_char_zero

section

noncomputable section

namespace multivariate_polynomial_homogeneous.number_field_height_witt

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField

private theorem monotone_lower_bound {p : ℕ} [Fact p.Prime] {K ν : Type} [Field K] {n : ℕ} {ω : ν → ℝ}
    {γ γ' : ℝ} (h : γ ≤ γ') : weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => n) K ω γ ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => n) K ω γ' :=
  restrictSupport_mono K fun _ ha => (show _ ≤ γ from ha).trans h

private theorem witt_function_monotone_in_k (p : ℕ) [Fact p.Prime] {K ν κ : Type} [Field K] (n : ℕ) {k k' : ℕ}
    (hk : k ≤ k') (r : witt_vector_family p κ (computable_with_exp_bound K
        fun _ : ν => n)) : bounded_height_framework.evaluation_submodule_bounded_height_framework p K n k r ≤ bounded_height_framework.evaluation_submodule_bounded_height_framework p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (monotone_lower_bound (by exact_mod_cast hk)))

private theorem le_some_function (k : ℕ) : k ≤ combined_degree_bound_number_field_height_witt k :=
  (Nat.le_self_pow two_ne_zero k).trans (k_squared_le_combined_bound k)

private theorem map_linear_map_le (p : ℕ) [Fact p.Prime] {K ι : Type} [Field K] {d n : ℕ}
    (c : Fin d → Fin d → WittVector p K) (ω : ι → ℝ) (γ : ℝ) :
    (weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι × Fin d => n) K (fun q => ω q.1) γ).map
      (witt_vector_endomorphism p K ι d n c).toLinearMap ≤
        weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι × Fin d => n) K (fun q => ω q.1) γ := by
  conv_lhs => rw [weight_le_submodule_graded_ideal_witt_constructions_2, restrictSupport_eq_span]
  rw [Submodule.map_span_le]
  rintro _ ⟨a, ha, rfl⟩
  exact restrictSupport_mono K (fun b hb => (show field_extension_degree p _ b = _ from hb).trans_le ha)
    (monomial_filtration_bound_number_field_height_witt p K ι d n c ω a)

private theorem exists_scalar_witt_vector_relation (p : ℕ) [Fact p.Prime] {K ι : Type} [Field K]
    [CharP K p] {d n : ℕ} (δ : WittVector p K) (w : Fin d → Fin d → WittVector p K)
    (Nf : MvPolynomial (Fin d) ℤ)
    (hN : ∏ i : Fin d, ∑ a : Fin d, C (w i a) * X a = map (Int.castRingHom _) Nf)
    (l : ι) (ε : ℤ) (hε : ε * ε = 1) :
    ∃ t : K, witt_vector_endomorphism p K ι d n (fun q a => δ * w q a)
        (∏ i, map_stab p (fun _ : ι × Fin d => n) K (X (l, i))) =
      t • map_stab p (fun _ : ι × Fin d => n) K
        (map (Int.castRingHom K) (C ε * rename (fun a => (l, a)) Nf)) := by
  set φ : WittVector p K →+* K := (iterateFrobenius K p (n - 1)).comp WittVector.constantCoeff
  have hφ : ∀ x : WittVector p K, x.coeff 0 ^ p ^ (n - 1) = φ x := fun _ => rfl
  have key : (∏ i : Fin d, ∑ a : Fin d, C (φ (w i a)) * X (l, a) : MvPolynomial (ι × Fin d) K) =
      rename (fun a => (l, a)) (map (Int.castRingHom K) Nf) := by
    rw [← RingHom.ext_int (φ.comp (Int.castRingHom _)) (Int.castRingHom K), ← map_map, ← hN]
    simp [map_prod, map_sum]
  have coefficients_realizable_as_mvpolynomials : (∏ i : Fin d, ∑ a : Fin d, C (φ (δ * w i a)) * X (l, a) :
      MvPolynomial (ι × Fin d) K) =
      (φ δ ^ d * ε : K) • map (Int.castRingHom K) (C ε * rename (fun a => (l, a)) Nf) := by
    simp only [map_mul φ, C_mul, mul_assoc, ← Finset.mul_sum]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, key,
      map_mul, map_C, map_rename, smul_eq_C_mul, eq_intCast, ← mul_assoc, ← C_pow, ← C_mul,
      mul_assoc, ← Int.cast_mul, hε, Int.cast_one, mul_one]
  refine ⟨φ δ ^ d * ε, ?_⟩
  rw [map_prod]
  simp only [frobenius_twist_coeff_zero, hφ]
  rw [← map_prod, coefficients_realizable_as_mvpolynomials, map_smul]

private theorem coeff_expansion_in_witt_vector {F : Type} [Field F] [NumberField F] {d : ℕ} {θ : 𝓞 F}
    {Δ : ℤ} {co : 𝓞 F →+ (Fin d → ℤ)} {p : ℕ} [Fact p.Prime] (hp : ¬ (p : ℤ) ∣ Δ)
    (co_intertwining : ∀ x : 𝓞 F, (Δ : 𝓞 F) * x = ∑ a : Fin d, co x a • θ ^ (a : ℕ))
    (σ : 𝓞 F →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (x : 𝓞 F) :
    ∑ a : Fin d, Ring.inverse (Δ : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) * σ (θ ^ (a : ℕ)) *
      (co x a : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) = σ x := by
  have hu := multivariate_polynomial_homogeneous.witt_vector_arithmetic.witt_vector_unit_criterion p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Δ hp
  simp_rw [mul_assoc, ← Finset.mul_sum, mul_comm (σ _), ← zsmul_eq_mul, ← map_zsmul, ← map_sum,
    ← co_intertwining, map_mul, map_intCast]
  exact Ring.inverse_mul_cancel_left _ _ hu

theorem main_witt_vector_conclusion {F : Type} [Field F] [NumberField F] {d : ℕ}
    {ι κ : Type} [Fintype ι] [DecidableEq ι] {n s k : ℕ} {θ : 𝓞 F}
    {f : Polynomial ℤ} {Δ : ℤ} {co : 𝓞 F →+ (Fin d → ℤ)} {Nf : MvPolynomial (Fin d) ℤ}
    {ρ' : κ × Fin d → MvPolynomial (ι × Fin d) ℤ} {z : ι → 𝓞 F} {ρ : κ → MvPolynomial ι (𝓞 F)}
    {u : ℕ → ι} {g : ℕ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ} {p : ℕ} [Fact p.Prime]
    {σ : Fin d → (𝓞 F →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))} (hT : number_field_power_basis_structure F d θ f Δ co)
    (nf_exists : ∀ m : Fin d → ℤ, eval m Nf = Algebra.norm ℤ (∑ a : Fin d, m a • θ ^ (a : ℕ)))
    (total_coeff_degree : ∀ i, (ρ i).totalDegree ≤ k)
    (hrel : ∀ i, ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F)) (ρ' (i, b)) =
      aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a))
        (homogenize_from_univariate (Δ : 𝓞 F) (k + 1) (ρ i)))
    (hp : ¬ (p : ℤ) ∣ Δ)
    (hσ : ∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (h_homogeneous_in_set : def_witt_vector_vanishing_condition p n s (combined_degree_bound_number_field_height_witt k) ρ'
      (fun q => τ q.1 + inverse_square_bound_bounded_height_framework k) (fun j => γ j + inverse_square_bound_bounded_height_framework k * k)
      (sign_adjusted_renamed_polynomial co Nf z u) g (fun q => co (z q.1) q.2)) :
    def_number_field_witt_vanishing p n s k σ z ρ u g τ γ := by
  intro G hG
  set c : Fin d → Fin d → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) := fun q a =>
    Ring.inverse (Δ : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) * σ q (θ ^ (a : ℕ))
  have hk : (k : ℝ) ≤ combined_degree_bound_number_field_height_witt k := by exact_mod_cast le_some_function k
  have hδ : 0 ≤ inverse_square_bound_bounded_height_framework k := by unfold inverse_square_bound_bounded_height_framework; positivity
  have is_unit_preserved_under_ring_map := map_linear_map_le p (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (ι := ι) (n := n) c
  have hD : (weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι × Fin d => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k).map
      (witt_vector_endomorphism p _ ι d n c).toLinearMap ≤
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι × Fin d => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (combined_degree_bound_number_field_height_witt k) :=
    (is_unit_preserved_under_ring_map (fun _ => 1) k).trans (monotone_lower_bound hk)
  have hB : ∀ j < s, (weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι × Fin d => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k ⊓
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι × Fin d => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun q => τ q.1) (γ j)).map
        (witt_vector_endomorphism p _ ι d n c).toLinearMap ≤
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι × Fin d => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (combined_degree_bound_number_field_height_witt k) ⊓
        weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι × Fin d => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun q => τ q.1 + inverse_square_bound_bounded_height_framework k)
          (γ j + inverse_square_bound_bounded_height_framework k * k) := by
    intro j _
    have e := shifted_filtration_ideal_bound p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (ι × Fin d) n k (fun q => τ q.1) (γ j) hδ
    refine (Submodule.map_inf_le _).trans (le_inf (inf_le_left.trans hD) ?_)
    exact (inf_le_inf (is_unit_preserved_under_ring_map (fun _ => 1) k) (is_unit_preserved_under_ring_map τ (γ j))).trans e
  have h0 := (coefficient_relation_ideal_containment p k (witt_vector_endomorphism p _ ι d n c)
    (fun q b => Ring.inverse (Δ : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) ^ (k + 1) * σ q (θ ^ (b : ℕ)))
    (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
      (fun l => teichm_ller_lift p (fun _ : ι × Fin d => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (l, q.2)) (ρ q.1))
    (fun i => aeval (teichm_ller_lift p (fun _ : ι × Fin d => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (ρ' i))
    (witt_coeff_eval2_expansion n k θ Δ ρ' ρ p σ hp total_coeff_degree hrel)).trans
      (witt_function_monotone_in_k p n (le_some_function k) _)
  have hN := norm_product_witt_polynomial_identity θ Nf p σ nf_exists hσ
  have hU : ∀ j < s, ∀ _ : Unit, witt_vector_endomorphism p _ ι d n c
      ((∏ i, map_stab p (fun _ : ι × Fin d => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (u j, i))) ^ g j) ∈
      Submodule.span (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {map_stab p (fun _ : ι × Fin d => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
        (map (Int.castRingHom _) (sign_adjusted_renamed_polynomial co Nf z u j)) ^ g j} := by
    intro j _ _
    obtain ⟨t, ht⟩ := exists_scalar_witt_vector_relation p (n := n) _ (fun q a => σ q (θ ^ (a : ℕ)))
      Nf hN (u j) (if 0 ≤ eval (co (z (u j))) Nf then 1 else -1) (by split_ifs <;> norm_num)
    rw [map_pow, ht, smul_pow]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have boolean_component_weight := h_homogeneous_in_set _ (null_ideal_monotone_map p hD hB h0 hU (Submodule.mem_map_of_mem hG))
  have existence_special_eigenvector : (fun q : ι × Fin d => ∑ a : Fin d,
      WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (c q.2 a) *
        int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun q : ι × Fin d => co (z q.1) q.2) (q.1, a)) =
      fun q => σ q.2 (z q.1) := by
    funext q
    simp only [Algebra.algebraMap_self, WittVector.map_id, int_to_witt_vector]
    exact coeff_expansion_in_witt_vector hp hT.product_expansion_via_structure_constants (σ q.2) (z q.1)
  rw [← existence_special_eigenvector, ← endomorphism_composition_formula]
  exact boolean_component_weight

end multivariate_polynomial_homogeneous.number_field_height_witt
