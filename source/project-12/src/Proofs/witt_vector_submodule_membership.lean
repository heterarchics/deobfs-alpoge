module

public import Proofs.witt_frobenius_endomorphism

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework
namespace witt_vector_submodule_membership
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField

section Gen
variable {K : Type} [Field K]

theorem map_submodule_le_of_support {σ₀ : Type} (ψ : MvPolynomial σ₀ K →ₐ[K] MvPolynomial σ₀ K)
    (M N : Submodule K (MvPolynomial σ₀ K))
    (h : ∀ P ∈ M, ∀ a ∈ P.support, ψ (monomial a 1) ∈ N) : M.map ψ.toLinearMap ≤ N := by
  rintro _ ⟨P, hP, rfl⟩
  rw [AlgHom.toLinearMap_apply, P.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have e : monomial a (P.coeff a) = P.coeff a • monomial a (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [e, map_smul]
  exact N.smul_mem _ (h P hP a ha)

theorem membership_monotone_in_gamma_witt_vector_submodule_membership {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {γ γ' : ℝ} {Q : computable_with_exp_bound K dep}
    (h : Q ∈ weight_eq_submodule p dep K ω γ) (hγ : γ ≤ γ') : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ' :=
  mem_closed_sublevel_iff.2 fun b hb => (mem_valuation_set_iff_val_eq.1 h b hb).le.trans hγ

theorem weighted_sublevel_set_monotone {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {γ γ' : ℝ} {Q : computable_with_exp_bound K dep}
    (h : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) (hγ : γ ≤ γ') : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ' :=
  mem_closed_sublevel_iff.2 fun b hb => (mem_closed_sublevel_iff.1 h b hb).trans hγ

theorem witt_function_monotone_in_k (p : ℕ) [Fact p.Prime] {ν κ : Type} (n : ℕ) {k k' : ℕ} (hk : k ≤ k')
    (r : main_hypothesis_structure_valuation_geometric_conditions_2 p κ (computable_with_exp_bound K fun _ : ν => n)) : evaluation_submodule_bounded_height_framework p K n k r ≤ evaluation_submodule_bounded_height_framework p K n k' r := by
  unfold evaluation_submodule_bounded_height_framework
  refine Submodule.map_mono (inf_le_inf_left _ fun Q hQ => weighted_sublevel_set_monotone hQ ?_)
  exact_mod_cast hk

end Gen

theorem k_leq_function_of_k (k : ℕ) : k ≤ combined_degree_bound_bounded_height_framework k := (Nat.le_self_pow two_ne_zero k).trans (lower_bound_by_square k)

section section_scope_2
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharP K p]

theorem witt_vector_product_coeff_identity {d : ℕ} {ι : Type} (l : ι) (m : ℕ) (δ : WittVector p K)
    (w : Fin d → Fin d → WittVector p K) (Nf : MvPolynomial (Fin d) ℤ)
    (hN : ∏ i : Fin d, ∑ a : Fin d, C (w i a) * X a = map (Int.castRingHom _) Nf) :
    (∏ i : Fin d, ∑ a : Fin d, C (((δ * w i a).coeff 0) ^ p ^ m) * X (l, a) : MvPolynomial (ι × Fin d) K) =
      C ((δ.coeff 0 ^ p ^ m) ^ d) * rename (fun a => (l, a)) (map (Int.castRingHom K) Nf) := by
  have hφ : ((iterateFrobenius K p m).comp (WittVector.constantCoeff (p := p) (R := K))).comp
      (Int.castRingHom (WittVector p K)) = Int.castRingHom K := RingHom.ext_int _ _
  have h2 : map (Int.castRingHom K) Nf =
      map ((iterateFrobenius K p m).comp (WittVector.constantCoeff (p := p) (R := K)))
        (∏ i : Fin d, ∑ a : Fin d, C (w i a) * X a) := by
    rw [hN, map_map, hφ]
  have hcc : ∀ x : WittVector p K, WittVector.constantCoeff (p := p) (R := K) x = x.coeff 0 := fun _ => rfl
  rw [h2]
  simp only [map_prod, map_sum, map_mul, map_C, map_X, rename_C, rename_X, RingHom.coe_comp,
    Function.comp_apply, iterateFrobenius_def, hcc, WittVector.mul_coeff_zero, mul_pow]
  simp only [mul_assoc, ← Finset.mul_sum, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, map_pow]

end section_scope_2

theorem span_membership_via_witt (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F] {d : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] (n : ℕ) (θ : 𝓞 F) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)) (Nf : MvPolynomial (Fin d) ℤ)
    (z : ι → 𝓞 F) (u : ℕ → ι) (σ : Fin d → (𝓞 F →+* (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))) (h_intro_var_10 : indeterminate_image_formula)
    (hN : ∏ i : Fin d, ∑ a : Fin d, C (σ i (θ ^ (a : ℕ))) * X a = map (Int.castRingHom _) Nf) (j e : ℕ) :
    (witt_frobenius_endomorphism p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) * σ q (θ ^ (a : ℕ)))) ((∏ i, map_stab p (fun _ : ι × Fin d => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (u j, i))) ^ e) ∈
      Submodule.span (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {map_stab p (fun _ : ι × Fin d => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (MvPolynomial.map (Int.castRingHom _) (sign_renamed_polynomial co Nf z u j)) ^ e} := by
  have hB' : ∀ i : Fin d, (witt_frobenius_endomorphism p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) * σ q (θ ^ (a : ℕ)))) (map_stab p (fun _ : ι × Fin d => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (u j, i))) =
      map_stab p (fun _ : ι × Fin d => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (∑ a : Fin d, C (((Ring.inverse (Δ : (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) * σ i (θ ^ (a : ℕ))).coeff 0) ^ p ^ (n - 1)) *
        X (u j, a)) := fun i => h_intro_var_10 p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ι d n _ (u j, i)
  have hA : (witt_frobenius_endomorphism p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) * σ q (θ ^ (a : ℕ)))) (∏ i, map_stab p (fun _ : ι × Fin d => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (u j, i))) =
      (((Ring.inverse (Δ : (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))).coeff 0 ^ p ^ (n - 1)) ^ d) •
        map_stab p (fun _ : ι × Fin d => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (rename (fun a => (u j, a)) (map (Int.castRingHom (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) Nf)) := by
    rw [map_prod, Finset.prod_congr rfl fun i _ => hB' i, ← map_prod (map_stab p (fun _ : ι × Fin d => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)),
      witt_vector_product_coeff_identity p (u j) (n - 1) _ (fun i a => σ i (θ ^ (a : ℕ))) Nf hN, ← smul_eq_C_mul, map_smul]
  obtain ⟨E, hE, implies_euclidean_plane⟩ : ∃ E : ℤ, sign_renamed_polynomial co Nf z u j = C E * rename (fun a => (u j, a)) Nf ∧ E * E = 1 :=
    ⟨_, rfl, by split_ifs <;> norm_num⟩
  have hU : map_stab p (fun _ : ι × Fin d => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (MvPolynomial.map (Int.castRingHom _) (sign_renamed_polynomial co Nf z u j)) =
      (E : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) • map_stab p (fun _ : ι × Fin d => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (rename (fun a => (u j, a)) (map (Int.castRingHom (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) Nf)) := by
    rw [hE, map_mul, map_C, map_rename, Int.coe_castRingHom, ← smul_eq_C_mul, map_smul]
  have lie_adj_intertwining : (E : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) * (E : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) = 1 := by rw [← Int.cast_mul, implies_euclidean_plane, Int.cast_one]
  rw [map_pow, hA, hU, smul_pow, smul_pow]
  refine Submodule.mem_span_singleton.2 ⟨(((Ring.inverse (Δ : (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))).coeff 0 ^ p ^ (n - 1)) ^ d) ^ e * (E : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) ^ e, ?_⟩
  rw [smul_smul, mul_assoc, ← mul_pow, lie_adj_intertwining, one_pow, mul_one]

theorem inverse_delta_expansion_identity (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F] {d : ℕ} (θ : 𝓞 F) (Δ : ℤ)
    (co : 𝓞 F →+ (Fin d → ℤ)) (σ : 𝓞 F →+* (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) (h_coeff_degree : ¬ (p : ℤ) ∣ Δ)
    (co_intertwining : ∀ x : 𝓞 F, (Δ : 𝓞 F) * x = ∑ a : Fin d, co x a • θ ^ (a : ℕ)) (x : 𝓞 F) :
    ∑ a : Fin d, WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (Ring.inverse (Δ : (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) * σ (θ ^ (a : ℕ))) *
      ((co x a : ℤ) : (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) = σ x := by
  have is_unit_preserved_under_ring_map : ∀ w : (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) w = w := fun w =>
    WittVector.ext fun i => by rw [WittVector.map_coeff]; rfl
  have hu : IsUnit (Δ : (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) := by
    apply WittVector.isUnit_of_coeff_zero_ne_zero
    have h0 : (Δ : (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))).coeff 0 = (Δ : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :=
      map_intCast (WittVector.constantCoeff (p := p) (R := (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) Δ
    rw [h0]
    intro h
    exact h_coeff_degree ((CharP.intCast_eq_zero_iff (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p Δ).1 h)
  simp only [is_unit_preserved_under_ring_map]
  calc ∑ a : Fin d, Ring.inverse (Δ : (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) * σ (θ ^ (a : ℕ)) * ((co x a : ℤ) : (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) =
        Ring.inverse (Δ : (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) * σ ((Δ : 𝓞 F) * x) := by
        rw [co_intertwining x, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_zsmul, zsmul_eq_mul]
        ring
    _ = σ x := by rw [map_mul, map_intCast, ← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]

end witt_vector_submodule_membership

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField

theorem main_theorem_implication_chain_holds_bounded_height_framework : main_theorem_implication_chain_bounded_height_framework := by
  intro algebraic_input h_eval_eq_5 h_intro_var_10 h_zero_monomial h_discriminant valuation_bound_submodule_2 h_main_hypothesis_3 h_bound_58 F _ _ d ι κ _ _ _ n s k θ f Δ co Nf ρ' z ρ u g τ γ p _ σ hθ h_theta_prop _hn nf_exists hρ hrel h_coeff_degree hσ h_homogeneous_in_set G hG
  have hN := h_bound_58 F d θ f Δ co Nf p σ hθ nf_exists hσ
  have boolean_component_weight : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι × Fin d => n) (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun q : ι × Fin d => co (z q.1) q.2)) ((witt_frobenius_endomorphism p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) * σ q (θ ^ (a : ℕ)))) G) = 0 := by
    refine h_homogeneous_in_set _ (h_zero_monomial p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (ι × Fin d) (κ × Fin d) (κ × Fin d) Unit n k (combined_degree_bound_bounded_height_framework k) s (witt_frobenius_endomorphism p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) * σ q (θ ^ (a : ℕ)))) (fun q : κ × Fin d => eval₂ ((WittVector.map C).comp (σ q.2)) (fun l => teichm_ller_lift p (fun _ : ι × Fin d => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (l, q.2)) (ρ q.1)) (fun i : κ × Fin d => aeval (teichm_ller_lift p (fun _ : ι × Fin d => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (ρ' i))
      (fun q => τ q.1) (fun q => τ q.1 + inverse_square_bound_bounded_height_framework k) γ (fun j => γ j + inverse_square_bound_bounded_height_framework k * k)
      (fun j _ => (∏ i, map_stab p (fun _ : ι × Fin d => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (u j, i))) ^ g j)
      (fun j _ => map_stab p (fun _ : ι × Fin d => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (MvPolynomial.map (Int.castRingHom _) (sign_renamed_polynomial co Nf z u j)) ^ g j)
      ?_ ?_ ?_ ?_ (Submodule.mem_map_of_mem hG))
    · refine witt_vector_submodule_membership.map_submodule_le_of_support _ _ _ fun P hP a ha => ?_
      have hd := algebraic_input p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) * σ q (θ ^ (a : ℕ))) (fun _ => 1) a
      refine witt_vector_submodule_membership.membership_monotone_in_gamma_witt_vector_submodule_membership hd ?_
      have h1 : dual_vector_sum_formula p (fun q : ι × Fin d => (fun _ : ι => (1 : ℝ)) q.1) a ≤ k := mem_closed_sublevel_iff.1 hP a ha
      exact h1.trans (by exact_mod_cast witt_vector_submodule_membership.k_leq_function_of_k k)
    · intro j _
      refine witt_vector_submodule_membership.map_submodule_le_of_support _ _ _ fun P hP a ha => ?_
      have hP1 : dual_vector_sum_formula p (fun q : ι × Fin d => (fun _ : ι => (1 : ℝ)) q.1) a ≤ k :=
        mem_closed_sublevel_iff.1 (Submodule.mem_inf.1 hP).1 a ha
      have hP2 : dual_vector_sum_formula p (fun q : ι × Fin d => τ q.1) a ≤ γ j := mem_closed_sublevel_iff.1 (Submodule.mem_inf.1 hP).2 a ha
      have moller_column_decomposition := witt_vector_submodule_membership.membership_monotone_in_gamma_witt_vector_submodule_membership (algebraic_input p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) * σ q (θ ^ (a : ℕ))) (fun _ => 1) a) hP1
      have modular_difference_expression_derivative := witt_vector_submodule_membership.membership_monotone_in_gamma_witt_vector_submodule_membership (algebraic_input p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) * σ q (θ ^ (a : ℕ))) τ a) hP2
      have hδ : (0 : ℝ) ≤ inverse_square_bound_bounded_height_framework k := by unfold inverse_square_bound_bounded_height_framework; positivity
      have h3 := h_discriminant p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (ι × Fin d) n k (fun q => τ q.1) (inverse_square_bound_bounded_height_framework k) (γ j) hδ (Submodule.mem_inf.2 ⟨moller_column_decomposition, modular_difference_expression_derivative⟩)
      exact Submodule.mem_inf.2 ⟨witt_vector_submodule_membership.weighted_sublevel_set_monotone moller_column_decomposition (by exact_mod_cast witt_vector_submodule_membership.k_leq_function_of_k k), h3⟩
    · exact (valuation_bound_submodule_2 p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (ι × Fin d) κ d n k (witt_frobenius_endomorphism p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) * σ q (θ ^ (a : ℕ)))) (fun q b => Ring.inverse (Δ : (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) ^ (k + 1) * σ q (θ ^ (b : ℕ))) (fun q : κ × Fin d => eval₂ ((WittVector.map C).comp (σ q.2)) (fun l => teichm_ller_lift p (fun _ : ι × Fin d => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (l, q.2)) (ρ q.1)) (fun i : κ × Fin d => aeval (teichm_ller_lift p (fun _ : ι × Fin d => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (ρ' i))
        (h_main_hypothesis_3 F d ι κ n k θ f Δ co ρ' ρ p σ hθ h_coeff_degree hρ hrel)).trans
        (witt_vector_submodule_membership.witt_function_monotone_in_k p n (witt_vector_submodule_membership.k_leq_function_of_k k) _)
    · intro j _ _
      exact witt_vector_submodule_membership.span_membership_via_witt p n θ Δ co Nf z u σ h_intro_var_10 hN j (g j)
  have hE := h_eval_eq_5 p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) * σ q (θ ^ (a : ℕ))) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun q : ι × Fin d => co (z q.1) q.2))
  have existence_special_eigenvector : (fun q : ι × Fin d => ∑ a : Fin d, WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) ((fun q a => Ring.inverse (Δ : (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) * σ q (θ ^ (a : ℕ))) q.2 a) *
      int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun q : ι × Fin d => co (z q.1) q.2) (q.1, a)) = fun q => σ q.2 (z q.1) :=
    funext fun q => witt_vector_submodule_membership.inverse_delta_expansion_identity p θ Δ co (σ q.2) h_coeff_degree hθ.coord (z q.1)
  have key : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι × Fin d => n) (fun q : ι × Fin d => σ q.2 (z q.1)) =
      (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι × Fin d => n) (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun q : ι × Fin d => co (z q.1) q.2))).comp (witt_frobenius_endomorphism p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) * σ q (θ ^ (a : ℕ)))) :=
    (congrArg (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι × Fin d => n)) existence_special_eigenvector.symm).trans hE.symm
  exact (DFunLike.congr_fun key G).trans (by rw [AlgHom.comp_apply]; exact boolean_component_weight)

end bounded_height_framework
