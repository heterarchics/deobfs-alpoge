module
public import Proofs.modified_derivative_jacobian
public import Proofs.integrality_trace_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.four_distinct_indices
open MvPolynomial NumberField diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding Module
open bounded_height_framework.V.adelic_transcendence_setup (weighted_norm_adelic_transcendence_setup)
open Fintype (card)
open scoped Pointwise

variable {γ σ : Type} {s r : ℕ}

private theorem ring_hom_commutes_with_construction_number_field_approximation_and_witt_vectors {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') (c : γ → S)
    (x : Fin s → S) (Θ : S) (W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    φ (poly_eval_via_split_hom c x Θ W) = poly_eval_via_split_hom (φ ∘ c) (φ ∘ x) (φ Θ) W := by
  rw [poly_eval_via_split_hom, poly_eval_via_split_hom, Polynomial.hom_eval₂]
  congr 1
  ext i
  · simp [eval_at_derivation]
  · cases i <;> simp [eval_at_derivation]

private theorem eval_poly_linear_in_z [Fintype γ] [DecidableEq γ] {S : Type} [Field S] (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)
    (z : γ ⊕ Fin s → S) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    𝒮.ratio_mod_p c t ϑ z f = ∑ k, z k * 𝒮.ratio_mod_p c t ϑ (Pi.single k 1) f := by
  classical
  simp only [structure_submodule_embedding_data.ratio_mod_p, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem eval_linearity [Fintype γ] [DecidableEq γ] {S : Type} [Field S] (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)
    (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.mv_polynomial_log_derivative c t ϑ z l = ∑ k, z k * 𝒮.mv_polynomial_log_derivative c t ϑ (Pi.single k 1) l := by
  simp only [structure_submodule_embedding_data.mv_polynomial_log_derivative, eval_poly_linear_in_z 𝒮 c t ϑ z, Finset.sum_div, mul_sub, Finset.sum_sub_distrib, mul_div_assoc]

private theorem map_commutes_with_S_function [Fintype γ] {S S' : Type} [Field S] [Field S'] (φ : S →+* S') (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r))
    (c : γ → S) (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    φ (𝒮.mv_polynomial_log_derivative c t ϑ z l) = 𝒮.mv_polynomial_log_derivative (φ ∘ c) (φ ∘ t) (φ ϑ) (φ ∘ z) l := by
  simp [structure_submodule_embedding_data.mv_polynomial_log_derivative, structure_submodule_embedding_data.ratio_mod_p, map_div₀, map_sub, map_mul, map_sum, ring_hom_commutes_with_construction_number_field_approximation_and_witt_vectors]

private theorem ring_hom_comm_ring_hom_solution_bounds_4 {S S' : Type} [Field S] [Field S'] (φ : S →+* S') (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r))
    (c : γ → S) (t : Fin s → S) (ϑ : S) (l : σ ⊕ Fin r) :
    φ (𝒮.var_image c t ϑ l) = 𝒮.var_image (φ ∘ c) (φ ∘ t) (φ ϑ) l := by
  simp [structure_submodule_embedding_data.var_image, map_div₀, ring_hom_commutes_with_construction_number_field_approximation_and_witt_vectors]

private theorem kaehler_diff_scalar_mem {S S' : Type} [Field S] [Field S'] (φ : S →+* S') (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r))
    (c : γ → S) (t : Fin s → S) (ϑ : S) (h : 𝒮.place_good_condition c t ϑ) : 𝒮.place_good_condition (φ ∘ c) (φ ∘ t) (φ ϑ) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, fun l => ?_⟩
  · rw [← ring_hom_commutes_with_construction_number_field_approximation_and_witt_vectors, h1, map_zero]
  · rw [← ring_hom_commutes_with_construction_number_field_approximation_and_witt_vectors]; exact (map_ne_zero φ).2 h2
  · rw [← ring_hom_comm_ring_hom_solution_bounds_4]; exact (map_ne_zero φ).2 (h3 l)


private theorem pi_single_ring_hom_comm_ring_hom_solution_bounds_2 [DecidableEq γ] {S S' : Type} [Field S] [Field S'] (φ : S →+* S') (k : γ ⊕ Fin s) :
    φ ∘ (Pi.single k 1 : γ ⊕ Fin s → S) = Pi.single k 1 := by
  funext x
  by_cases hx : x = k
  · subst hx; simp
  · simp [hx]

private theorem eval_additive_in_y [Fintype γ] [DecidableEq γ] {S : Type} [Field S] (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)
    (u : γ → S) (v : Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.mv_polynomial_log_derivative c t ϑ (Sum.elim u v) l = ∑ k, u k * 𝒮.mv_polynomial_log_derivative c t ϑ (Pi.single (.inl k) 1) l +
      ∑ j, v j * 𝒮.mv_polynomial_log_derivative c t ϑ (Pi.single (.inr j) 1) l := by
  rw [eval_linearity, Fintype.sum_sum_type]
  rfl

private theorem as_determinant [Fintype γ] [DecidableEq γ] {S : Type} [Field S] (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)
    (I : Fin s → σ ⊕ Fin r) :
    𝒮.det_update_col_def c t ϑ I = (Matrix.of fun j i => 𝒮.mv_polynomial_log_derivative c t ϑ (Pi.single (.inr j) 1) (I i)).det := by
  unfold structure_submodule_embedding_data.det_update_col_def
  congr 1
  ext j i
  rw [Matrix.of_apply, Matrix.of_apply, eval_additive_in_y]
  simp [Pi.single_apply]

private theorem eval_basis_commutes_with_ring_hom [Fintype γ] [DecidableEq γ] {S S' : Type} [Field S] [Field S'] (φ : S →+* S') (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r))
    (c : γ → S) (t : Fin s → S) (ϑ : S) (k : γ ⊕ Fin s) (l : σ ⊕ Fin r) :
    𝒮.mv_polynomial_log_derivative (φ ∘ c) (φ ∘ t) (φ ϑ) (Pi.single k 1) l = φ (𝒮.mv_polynomial_log_derivative c t ϑ (Pi.single k 1) l) := by
  rw [map_commutes_with_S_function, pi_single_ring_hom_comm_ring_hom_solution_bounds_2]

private theorem ring_hom_commutes_with_aeval_gaussian_theta_transformations {ι S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') (f : ι → S)
    (P : MvPolynomial ι ℤ) : φ (aeval f P) = aeval (φ ∘ f) P := by
  rw [aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

private theorem eval_trace_scaling [Fintype γ] [DecidableEq γ] {E : Type} [Field E] [NumberField E] (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r)) (c : γ → ℚ)
    (t : Fin s → ℚ) (ϑ : ℚ) (K : ℕ) (ω : E) (x : γ ⊕ Fin s → E) (l : σ ⊕ Fin r) :
    𝒮.mv_polynomial_log_derivative c t ϑ (fun k => K * Algebra.trace ℚ E (ω * x k)) l = K * Algebra.trace ℚ E
      (ω * 𝒮.mv_polynomial_log_derivative (algebraMap ℚ E ∘ c) (algebraMap ℚ E ∘ t) (algebraMap ℚ E ϑ) x l) := by
  rw [eval_linearity, eval_linearity (z := x)]
  simp_rw [eval_basis_commutes_with_ring_hom]
  rw [kaehler_trace_equivalence_heights_valuations_kahler.trace_mul_sum_rational_scalars, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem predicate_trace_preservation [Fintype γ] [DecidableEq γ] [Fintype σ] [DecidableEq σ] {E : Type} [Field E] [NumberField E] (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r))
    (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → ℚ) (t : Fin s → ℚ) (ϑ : ℚ) (K : ℕ) (ω : E) (u : γ → E)
    (h : 𝒮.pderivative_vanishing_condition ρ (algebraMap ℚ E ∘ c) (algebraMap ℚ E ∘ t) (algebraMap ℚ E ϑ) u) :
    𝒮.pderivative_vanishing_condition ρ c t ϑ (fun k => K * Algebra.trace ℚ E (ω * u k)) := by
  intro i
  have e1 : ∀ l, 𝒮.mv_polynomial_log_derivative c t ϑ (Sum.elim (fun k => K * Algebra.trace ℚ E (ω * u k)) 0) l = K *
      Algebra.trace ℚ E (ω * 𝒮.mv_polynomial_log_derivative (algebraMap ℚ E ∘ c) (algebraMap ℚ E ∘ t) (algebraMap ℚ E ϑ)
        (Sum.elim u 0) l) := by
    intro l
    rw [← eval_trace_scaling]
    congr 1
    funext k
    cases k <;> simp
  simp_rw [e1]
  rw [← mul_zero (K : ℚ), ← map_zero (Algebra.trace ℚ E), ← mul_zero ω, ← h i, Finset.mul_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hc : 𝒮.var_image (algebraMap ℚ E ∘ c) (algebraMap ℚ E ∘ t) (algebraMap ℚ E ϑ) = algebraMap ℚ E ∘ 𝒮.var_image c t ϑ :=
    funext fun l => (ring_hom_comm_ring_hom_solution_bounds_4 _ _ _ _ _ l).symm
  rw [hc, ← ring_hom_commutes_with_aeval_gaussian_theta_transformations, Function.comp_apply,
    show ω * (algebraMap ℚ E (aeval (𝒮.var_image c t ϑ) (pderiv l (ρ i))) * (algebraMap ℚ E (𝒮.var_image c t ϑ l) *
      𝒮.mv_polynomial_log_derivative (algebraMap ℚ E ∘ c) (algebraMap ℚ E ∘ t) (algebraMap ℚ E ϑ) (Sum.elim u 0) l)) =
      (aeval (𝒮.var_image c t ϑ) (pderiv l (ρ i)) * 𝒮.var_image c t ϑ l) • (ω *
      𝒮.mv_polynomial_log_derivative (algebraMap ℚ E ∘ c) (algebraMap ℚ E ∘ t) (algebraMap ℚ E ϑ) (Sum.elim u 0) l) by
      rw [Algebra.smul_def, map_mul]; ring, map_smul, smul_eq_mul]
  ring

private theorem ring_hom_comm_ring_hom_solution_bounds_5 [Fintype γ] [DecidableEq γ] {S S' : Type} [Field S] [Field S'] (φ : S →+* S') (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r))
    (c : γ → S) (t : Fin s → S) (ϑ : S) (I : Fin s → σ ⊕ Fin r) :
    𝒮.det_update_col_def (φ ∘ c) (φ ∘ t) (φ ϑ) I = φ (𝒮.det_update_col_def c t ϑ I) := by
  rw [as_determinant, as_determinant, RingHom.map_det]
  congr 1
  ext j i
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.of_apply, eval_basis_commutes_with_ring_hom]

private theorem nat_cast_is_integral_number_field_approximation_and_witt_vectors {E : Type} [Field E] (m : ℕ) : IsIntegral ℤ (m : E) := by
  have : IsIntegral ℤ (algebraMap ℤ E (m : ℤ)) := isIntegral_algebraMap
  simpa using this

private theorem ht_bound_by_log (m : ℤ) {B : ℝ} (hB1 : 1 ≤ B) (hm : |(m : ℝ)| ≤ B) : ht (m : ℚ) ≤ Real.log B := by
  rw [ht, Module.finrank_self, Nat.cast_one, div_one, Height.logHeight₁_eq_log_mulHeight₁, Rat.mulHeight₁_eq_max]
  apply Real.log_le_log (by simp)
  rw [Rat.num_intCast, Rat.den_intCast]
  rcases le_total m.natAbs 1 with h | h
  · rw [max_eq_right h]; simpa using hB1
  · rw [max_eq_left h, Nat.cast_natAbs, Int.cast_abs]; exact hm

theorem height_bound_integer_solutions_holds : height_bound_for_integer_solutions := by
  intro γ σ E _ _ _ _ _ s r n N 𝒮 ρ c h y z q t₀ h_total_degree_bound_4 hW hd hy hN h1 hyh hz hq
  classical
  have moller_column_decomposition : 1 ≤ finrank ℚ E := Module.finrank_pos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast moller_column_decomposition.trans hd
  set R : ℝ := Real.exp (N * h) with r_def
  have h_nonneg_mul : (N : ℝ) ≤ N * h := by nlinarith
  have valuation_compat : 2 ≤ R := by have := Real.add_one_le_exp (N * h); linarith
  have hR1 : 1 ≤ R := by linarith
  have h_reduction_bound : (N : ℝ) ≤ R := by have := Real.add_one_le_exp (N * h); linarith
  have hmul : ∀ x ∈ y, Height.mulHeight₁ x ≤ R := by
    intro x hx
    rw [← Real.exp_log (Height.mulHeight₁_pos x), ← Height.logHeight₁_eq_log_mulHeight₁]
    apply Real.exp_le_exp.2
    have hx' := hyh x hx
    rw [ht, div_le_iff₀ (by exact_mod_cast Module.finrank_pos)] at hx'
    have : (finrank ℚ E : ℝ) * h ≤ N * h := mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (by linarith)
    linarith
  have hconj : ∀ x ∈ y, ∀ τ : E →+* ℂ, ‖τ x‖ ≤ R := fun x hx τ =>
    (kaehler_trace_equivalence_heights_valuations_kahler.embedding_bounded_by_mul_height_trace_norm_and_integrality_bounds x τ).trans (hmul x hx)
  choose iterate_99 nat_mul_height h_nat_le_height h_nat_mul_height using fun x : E => NumberField.exists_nat_le_mulHeight₁ x
  set D₀ : ℕ := ∏ x ∈ y, iterate_99 x with d0_def
  have integral_mul : ∀ x ∈ y, IsIntegral ℤ ((D₀ : E) * x) := by
    intro x hx
    rw [d0_def, ← Finset.mul_prod_erase y iterate_99 hx, Nat.cast_mul, mul_comm (iterate_99 x : E), mul_assoc]
    exact (nat_cast_is_integral_number_field_approximation_and_witt_vectors _).mul (h_nat_mul_height x)
  have h_d0_le_rn : (D₀ : ℝ) ≤ R ^ N := by
    rw [d0_def, Nat.cast_prod]
    calc ∏ x ∈ y, (iterate_99 x : ℝ) ≤ ∏ _x ∈ y, R :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun x hx => (h_nat_le_height x).trans (hmul x hx)
      _ = R ^ y.card := Finset.prod_const R
      _ ≤ R ^ N := pow_le_pow_right₀ hR1 hy
  set Y : Set E := (y : Set E)
  set M : Submodule ℚ E := Submodule.span ℚ (insert 1 Y)
  obtain ⟨j, h_j_def, hj⟩ := kaehler_trace_equivalence_heights_valuations_kahler.submodule_power_stabilizes M (Submodule.subset_span (Set.mem_insert _ _))
  have h_power_eq_2 : j ≤ N := h_j_def.trans hd
  set F := M ^ j with h_theta_zero_linear
  have adjoin_le_sup : F * M ≤ F := by rw [h_theta_zero_linear, ← pow_succ, hj]
  have h_le_hi : ∀ a ∈ F, ∀ b ∈ F, a * b ∈ F := fun a ha b hb =>
    kaehler_trace_equivalence_heights_valuations_kahler.hundred_q_pow_i_le_q_pow_j adjoin_le_sup j (Submodule.mul_mem_mul ha hb)
  have h_one_mem : (1 : E) ∈ F := by
    simpa using Submodule.pow_mem_pow M (Submodule.subset_span (Set.mem_insert 1 Y)) j
  have primitive_recursive_primitive_recursive_approximation_3 : ∀ x ∈ y, x ∈ F := fun x hx => by
    simpa using adjoin_le_sup (Submodule.mul_mem_mul h_one_mem (Submodule.subset_span (Set.mem_insert_of_mem _ hx)))
  have hinv : ∀ x ∈ F, x⁻¹ ∈ F := fun x hx => by
    let A : Subalgebra ℚ E :=
      { carrier := F
        mul_mem' := fun ha hb => h_le_hi _ ha _ hb
        one_mem' := h_one_mem
        add_mem' := F.add_mem
        zero_mem' := F.zero_mem
        algebraMap_mem' := fun a => by rw [Algebra.algebraMap_eq_smul_one]; exact F.smul_mem a h_one_mem }
    exact A.inv_mem_of_algebraic (x := ⟨x, hx⟩) (Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨ι, _, ω, β, trace_decomp_witness, hrec⟩ := kaehler_trace_equivalence_heights_valuations_kahler.trace_decomposition_of_invertible_submodule F _ (Submodule.span_pow _ j).symm hinv
  have omega_witness_2 : ∀ i, (∀ τ : E →+* ℂ, ‖τ (ω i)‖ ≤ R ^ N) ∧ IsIntegral ℤ ((D₀ : E) ^ N * ω i) := by
    intro i
    obtain ⟨h_coeff_eq_9, h2'⟩ := kaehler_trace_equivalence_heights_valuations_kahler.power_of_set_norm_and_integrality Y D₀ hR1 (fun x hx => ⟨hconj x hx, integral_mul x hx⟩) j (ω i) (trace_decomp_witness i)
    refine ⟨fun τ => (h_coeff_eq_9 τ).trans (pow_le_pow_right₀ hR1 h_power_eq_2), ?_⟩
    rw [show (D₀ : E) ^ N * ω i = (D₀ : E) ^ (N - j) * ((D₀ : E) ^ j * ω i) by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel h_power_eq_2]]
    exact ((nat_cast_is_integral_number_field_approximation_and_witt_vectors D₀).pow _).mul h2'
  set φ : ℚ →+* E := algebraMap ℚ E with hφ
  let U : ι × Fin (card σ) → γ → E := fun p k => φ (Algebra.trace ℚ E (ω p.1 * z p.2 k))
  have z_in_span : ∀ b, z b ∈ Submodule.span E (Set.range U) := by
    intro b
    have e : z b = ∑ i, β i • U (i, b) := by
      funext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, U]
      conv_lhs => rw [hrec _ (primitive_recursive_primitive_recursive_approximation_3 _ (hz b k))]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [e]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, b), rfl⟩)
  let A : Matrix γ σ E := Matrix.of fun k i => 𝒮.mv_polynomial_log_derivative (φ ∘ c) t₀ h_total_degree_bound_4 (Pi.single (.inl k) 1) (.inl i)
  let T : Matrix (Fin s) σ E := Matrix.of fun j i => 𝒮.mv_polynomial_log_derivative (φ ∘ c) t₀ h_total_degree_bound_4 (Pi.single (.inr j) 1) (.inl i)
  have homogeneous_submodule_as_span : ∀ (u : γ → E) (v : Fin s → E) (i : σ),
      𝒮.mv_polynomial_log_derivative (φ ∘ c) t₀ h_total_degree_bound_4 (Sum.elim u v) (.inl i) = Matrix.vecMul u A i + Matrix.vecMul v T i := by
    intro u v i
    rw [eval_additive_in_y]
    rfl
  obtain ⟨e, he⟩ := kaehler_trace_equivalence_heights_valuations_kahler.matrix_span_decomposition A T U z z_in_span fun v => by
    obtain ⟨evaluate_y_over_D, y', boolean_component_weight⟩ := hW.2.2.1 v
    exact ⟨evaluate_y_over_D, y', funext fun i => by rw [boolean_component_weight i, homogeneous_submodule_as_span, Pi.add_apply]⟩
  let ω' : Fin (card σ) → E := fun b => (e b).elim 0 fun p => ω p.1
  let b' : Fin (card σ) → Fin (card σ) := fun b => (e b).elim b fun p => p.2
  have h_analytic_at_5 : ∀ b, (e b).elim 0 U = fun k => φ (Algebra.trace ℚ E (ω' b * z (b' b) k)) := by
    intro b
    simp only [U, ω', b']
    cases e b <;> funext k <;> simp
  have h_bounded_and_integral : ∀ b, (∀ τ : E →+* ℂ, ‖τ (ω' b)‖ ≤ R ^ N) ∧ IsIntegral ℤ ((D₀ : E) ^ N * ω' b) := by
    intro b
    cases hb : e b with
    | none => simp [ω', hb, isIntegral_zero, pow_nonneg (zero_le_one.trans hR1)]
    | some p => simpa [ω', hb] using omega_witness_2 p.1
  set K : ℕ := D₀ ^ (N + 1) with hK
  have k_div_r_nonneg : (K : ℝ) ≤ R ^ (N * (N + 1)) := by
    rw [hK, Nat.cast_pow, pow_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h_d0_le_rn _
  have hint : ∀ b k, ∃ m : ℤ, (m : ℚ) = K * Algebra.trace ℚ E (ω' b * z (b' b) k) := by
    intro b k
    obtain ⟨m, hm⟩ := kaehler_trace_equivalence_heights_valuations_kahler.trace_is_integer_trace_norm_and_integrality_bounds ((h_bounded_and_integral b).2.mul (integral_mul _ (hz _ k)))
    refine ⟨m, ?_⟩
    rw [hm, show (D₀ : E) ^ N * ω' b * ((D₀ : E) * z (b' b) k) = ((K : ℕ) : E) * (ω' b * z (b' b) k) by
      rw [hK]; push_cast; ring, kaehler_trace_equivalence_heights_valuations_kahler.trace_nat_scalar_mul]
  choose z' hz' using hint
  have trace_inequality : ∀ (a x : E) {A' B' : ℝ}, 0 ≤ A' → 0 ≤ B' → (∀ τ : E →+* ℂ, ‖τ a‖ ≤ A') →
      (∀ τ : E →+* ℂ, ‖τ x‖ ≤ B') → |((Algebra.trace ℚ E (a * x) : ℚ) : ℝ)| ≤ N * (A' * B') := by
    intro a x A' B' hA hB ha hx
    refine (kaehler_trace_equivalence_heights_valuations_kahler.trace_bounded_by_mul_height _).trans ?_
    calc ∑ τ : E →ₐ[ℚ] ℂ, ‖τ (a * x)‖ ≤ ∑ alg_hom_2 : E →ₐ[ℚ] ℂ, A' * B' := Finset.sum_le_sum fun τ _ => by
          rw [map_mul, norm_mul]
          exact mul_le_mul (ha (τ : E →+* ℂ)) (hx (τ : E →+* ℂ)) (norm_nonneg _) hA
      _ = finrank ℚ E * (A' * B') := by rw [Finset.sum_const, Finset.card_univ, AlgHom.card ℚ E ℂ, nsmul_eq_mul]
      _ ≤ N * (A' * B') := mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (mul_nonneg hA hB)
  have h_r_nonneg : 0 ≤ R := by linarith
  have h_poly_ineq_3 : N * (N + 1) + N + 5 ≤ (N + 2) ^ 5 := by
    have n_ge_one : 1 ≤ N := by exact_mod_cast hN1
    calc N * (N + 1) + N + 5 ≤ (N + 2) ^ 2 := by nlinarith
      _ ≤ (N + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have exp_nilpotent_intertiner : ((N * (N + 1) + N + 5 : ℕ) : ℝ) * (N * h) ≤ (N + 2) ^ 6 * h := by
    have : (N * (N + 1) + N + 5) * N ≤ (N + 2) ^ 6 := by
      calc (N * (N + 1) + N + 5) * N ≤ (N + 2) ^ 5 * (N + 2) := Nat.mul_le_mul h_poly_ineq_3 (by omega)
        _ = (N + 2) ^ 6 := by ring
    have h' : ((N * (N + 1) + N + 5 : ℕ) : ℝ) * N ≤ (N + 2) ^ 6 := by exact_mod_cast this
    calc ((N * (N + 1) + N + 5 : ℕ) : ℝ) * (N * h) = ((N * (N + 1) + N + 5 : ℕ) : ℝ) * N * h := by ring
      _ ≤ (N + 2) ^ 6 * h := mul_le_mul_of_nonneg_right h' (by linarith)
  have h_log_pow_eq : ∀ a : ℕ, Real.log (R ^ a) = a * (N * h) := fun a => by rw [Real.log_pow, r_def, Real.log_exp]
  set m₁ : ℕ := ⌈R ^ (N * (N + 1) + N + 4)⌉₊ with hm₁
  have h_m1_pos : 0 < m₁ := Nat.ceil_pos.2 (pow_pos (by linarith) _)
  have m1_le_r_pow : (m₁ : ℝ) ≤ R ^ (N * (N + 1) + N + 5) := by
    have h_coeff_eq_9 : 1 ≤ R ^ (N * (N + 1) + N + 4) := one_le_pow₀ hR1
    calc (m₁ : ℝ) ≤ R ^ (N * (N + 1) + N + 4) + 1 := (Nat.ceil_lt_add_one (by linarith)).le
      _ ≤ R ^ (N * (N + 1) + N + 4) * R := by nlinarith
      _ = R ^ (N * (N + 1) + N + 5) := by rw [← pow_succ]
  refine ⟨z', 1, m₁, one_pos, h_m1_pos, ?_, ?_, ?_, ?_⟩
  · simp only [Nat.cast_one, one_mul]
    calc Real.log m₁ ≤ Real.log (R ^ (N * (N + 1) + N + 5)) := Real.log_le_log (by exact_mod_cast h_m1_pos) m1_le_r_pow
      _ = ((N * (N + 1) + N + 5 : ℕ) : ℝ) * (N * h) := h_log_pow_eq _
      _ ≤ _ := exp_nilpotent_intertiner
  · intro b k
    have hb : |((z' b k : ℤ) : ℝ)| ≤ R ^ (N * (N + 1) + N + 2) := by
      have e1 : ((z' b k : ℤ) : ℝ) = (K : ℝ) * ((Algebra.trace ℚ E (ω' b * z (b' b) k) : ℚ) : ℝ) := by
        have := congrArg (fun x : ℚ => (x : ℝ)) (hz' b k)
        push_cast at this ⊢
        exact this
      rw [e1, abs_mul, Nat.abs_cast]
      have pred_trace := trace_inequality (ω' b) (z (b' b) k) (pow_nonneg h_r_nonneg N) h_r_nonneg (h_bounded_and_integral b).1 (hconj _ (hz _ k))
      calc (K : ℝ) * |((Algebra.trace ℚ E (ω' b * z (b' b) k) : ℚ) : ℝ)| ≤ R ^ (N * (N + 1)) * (N * (R ^ N * R)) :=
            mul_le_mul k_div_r_nonneg pred_trace (abs_nonneg _) (pow_nonneg h_r_nonneg _)
        _ ≤ R ^ (N * (N + 1)) * (R * (R ^ N * R)) := by gcongr
        _ = R ^ (N * (N + 1) + N + 2) := by ring
    calc ht ((z' b k : ℤ) : ℚ) ≤ Real.log (R ^ (N * (N + 1) + N + 2)) := ht_bound_by_log _ (one_le_pow₀ hR1) hb
      _ = ((N * (N + 1) + N + 2 : ℕ) : ℝ) * (N * h) := h_log_pow_eq _
      _ ≤ ((N * (N + 1) + N + 5 : ℕ) : ℝ) * (N * h) := by
          apply mul_le_mul_of_nonneg_right _ (by nlinarith)
          exact_mod_cast (by omega : N * (N + 1) + N + 2 ≤ N * (N + 1) + N + 5)
      _ ≤ _ := exp_nilpotent_intertiner
  · intro v
    obtain ⟨evaluate_y_over_D, y', boolean_component_weight⟩ := he v
    have h_d_pos : 0 < D₀ := Finset.prod_pos fun x _ => Nat.pos_of_ne_zero (nat_mul_height x)
    have hK0 : (K : E) ≠ 0 := by rw [hK]; exact_mod_cast (pow_pos h_d_pos _).ne'
    refine ⟨evaluate_y_over_D, fun b => y' b / K, fun i => ?_⟩
    rw [homogeneous_submodule_as_span, congrFun boolean_component_weight i, Pi.add_apply]
    congr 2
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [h_analytic_at_5]
    funext k
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← map_intCast φ, hz' b k, φ.map_mul, map_natCast]
    field_simp
  · intro t ϑ hreg b
    have h_kaehler_diff_mem := kaehler_diff_scalar_mem φ 𝒮 c t ϑ hreg
    obtain ⟨h_w_exists_2, q_exists⟩ := hW.2.2.2 E (φ ∘ t) (φ ϑ) h_kaehler_diff_mem (b' b)
    refine ⟨?_, ?_⟩
    · have e : (fun k => ((z' b k : ℤ) : ℚ)) = fun k => (K : ℚ) * Algebra.trace ℚ E (ω' b * z (b' b) k) :=
        funext (hz' b)
      rw [e]
      exact predicate_trace_preservation 𝒮 ρ c t ϑ K (ω' b) (z (b' b)) h_w_exists_2
    intro w I v exists_orthogonal_nilpotent_element hmax boolean_component_weight l
    set aQ : γ ⊕ Fin s → σ ⊕ Fin r → ℚ := fun k l => 𝒮.mv_polynomial_log_derivative c t ϑ (Pi.single k 1) l with h_log_deriv
    let lie_algebra_complexification : Matrix (Fin s) (Fin s) ℚ := Matrix.of fun j i => aQ (.inr j) (I i)
    have h_det_ne_zero_5 : lie_algebra_complexification.det ≠ 0 := by rw [← as_determinant]; exact exists_orthogonal_nilpotent_element
    let valuation_frobenius_approximation : Matrix (Fin s) (Fin s) E := Matrix.of fun j i => φ (aQ (.inr j) (I i))
    have det_ne_zero_6 : valuation_frobenius_approximation.det ≠ 0 := by
      have : valuation_frobenius_approximation = φ.mapMatrix lie_algebra_complexification := by ext; rfl
      rw [this, ← RingHom.map_det]
      exact (map_ne_zero φ).2 h_det_ne_zero_5
    have hLE : ∀ (u : γ → E) (v : Fin s → E) l, 𝒮.mv_polynomial_log_derivative (φ ∘ c) (φ ∘ t) (φ ϑ) (Sum.elim u v) l =
        ∑ k, u k * φ (aQ (.inl k) l) + ∑ j, v j * φ (aQ (.inr j) l) := by
      intro u v l
      rw [eval_additive_in_y]
      simp only [eval_basis_commutes_with_ring_hom, h_log_deriv]
    let exp_quadratic_approx : Fin s → E := fun i => ∑ k, z (b' b) k * φ (aQ (.inl k) (I i))
    let im_norm_product_bound : Fin s → E := Matrix.vecMul (-exp_quadratic_approx) valuation_frobenius_approximation⁻¹
    have h_y_witness : Matrix.vecMul im_norm_product_bound valuation_frobenius_approximation = -exp_quadratic_approx := by
      simp only [im_norm_product_bound, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 det_ne_zero_6), Matrix.vecMul_one]
    have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ i, 𝒮.mv_polynomial_log_derivative (φ ∘ c) (φ ∘ t) (φ ϑ) (Sum.elim (z (b' b)) im_norm_product_bound) (I i) = 0 := by
      intro i
      rw [hLE]
      have := congrFun h_y_witness i
      simp only [Matrix.vecMul, dotProduct, valuation_frobenius_approximation, Matrix.of_apply, Pi.neg_apply] at this
      rw [this]
      simp [exp_quadratic_approx]
    have det_commutes : ∀ I', 𝒮.det_update_col_def (φ ∘ c) (φ ∘ t) (φ ϑ) I' = φ (𝒮.det_update_col_def c t ϑ I') := fun I' =>
      ring_hom_comm_ring_hom_solution_bounds_5 φ 𝒮 c t ϑ I'
    have h_det_ne_zero_14 : 𝒮.det_update_col_def (φ ∘ c) (φ ∘ t) (φ ϑ) I ≠ 0 := by rw [det_commutes]; exact (map_ne_zero φ).2 exists_orthogonal_nilpotent_element
    have h_orthogonal := q_exists I im_norm_product_bound h_det_ne_zero_14 house_zero_eq_zero_house_function_and_theta_polynomials l
    set ratio_def : (Fin s → σ ⊕ Fin r) → ℚ := fun I' => 𝒮.det_update_col_def c t ϑ I' / 𝒮.det_update_col_def c t ϑ I with h_ratio
    have h_ratio_in_oval : (fun I' => 𝒮.det_update_col_def (φ ∘ c) (φ ∘ t) (φ ϑ) I' / 𝒮.det_update_col_def (φ ∘ c) (φ ∘ t) (φ ϑ) I) =
        fun I' => φ (ratio_def I') := by
      funext I'
      rw [h_ratio, map_div₀, det_commutes, det_commutes]
    simp only [Algebra.algebraMap_self, RingHom.coe_id, Function.id_comp] at h_orthogonal
    simp only [h_ratio_in_oval] at h_orthogonal
    set sharp_mordell_instances := 𝒮.mv_polynomial_log_derivative (φ ∘ c) (φ ∘ t) (φ ϑ) (Sum.elim (z (b' b)) im_norm_product_bound) l with h_mordell_instances
    let v' : Fin s → ℚ := fun j => K * Algebra.trace ℚ E (ω' b * im_norm_product_bound j)
    have hdir : Sum.elim (fun k => ((z' b k : ℤ) : ℚ)) v' =
        fun k => (K : ℚ) * Algebra.trace ℚ E (ω' b * (Sum.elim (z (b' b)) im_norm_product_bound) k) := by
      funext k
      cases k with
      | inl k => exact hz' b k
      | inr j => rfl
    have complex_sign_to_zmod2 : ∀ l', 𝒮.mv_polynomial_log_derivative c t ϑ (Sum.elim (fun k => ((z' b k : ℤ) : ℚ)) v') l' =
        K * Algebra.trace ℚ E (ω' b * 𝒮.mv_polynomial_log_derivative (φ ∘ c) (φ ∘ t) (φ ϑ) (Sum.elim (z (b' b)) im_norm_product_bound) l') := by
      intro l'
      rw [hdir, eval_trace_scaling]
    have hv' : ∀ i, 𝒮.mv_polynomial_log_derivative c t ϑ (Sum.elim (fun k => ((z' b k : ℤ) : ℚ)) v') (I i) = 0 := by
      intro i
      rw [complex_sign_to_zmod2, house_zero_eq_zero_house_function_and_theta_polynomials, mul_zero, map_zero, mul_zero]
    have h_mul_self_sqrt : v = v' := by
      have hdiff : Matrix.vecMul (v - v') lie_algebra_complexification = 0 := by
        funext i
        have h1 := boolean_component_weight i
        have h2 := hv' i
        rw [eval_additive_in_y] at h1 h2
        simp only [Matrix.vecMul, dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.zero_apply, lie_algebra_complexification,
          Matrix.of_apply, h_log_deriv]
        linarith
      have := congrArg (fun x => Matrix.vecMul x lie_algebra_complexification⁻¹) hdiff
      simp only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h_det_ne_zero_5), Matrix.vecMul_one,
        Matrix.zero_vecMul] at this
      exact sub_eq_zero.1 this
    rw [h_mul_self_sqrt, complex_sign_to_zmod2]
    have hcard : (n : ℝ) * ((n + 1 : ℝ) ^ card (Fin s → σ ⊕ Fin r)) ≤ N := by
      have : n * (n + 1) ^ card (Fin s → σ ⊕ Fin r) ≤ N := by
        rw [show card (Fin s → σ ⊕ Fin r) = (card σ + r) ^ s by simp [Fintype.card_sum]]
        calc n * (n + 1) ^ ((card σ + r) ^ s) ≤ (n + 1) * (n + 1) ^ ((card σ + r) ^ s) :=
              Nat.mul_le_mul_right _ (by omega)
          _ = (n + 1) ^ ((card σ + r) ^ s + 1) := by ring
          _ ≤ N := hN
      exact_mod_cast this
    cases w with
    | none =>
      simp only [weighted_norm_adelic_transcendence_setup, Option.elim, Nat.cast_one, one_mul]
      have hρ : ∀ I', |(ratio_def I' : ℝ)| ≤ 1 := by
        intro I'
        have := hmax I'
        simp only [weighted_norm_adelic_transcendence_setup, Option.elim] at this
        rw [h_ratio, Rat.cast_div, abs_div, div_le_one (abs_pos.2 (by exact_mod_cast exists_orthogonal_nilpotent_element))]
        exact this
      have h_norm_bound_13 : ∀ τ : E →+* ℂ, ‖τ sharp_mordell_instances‖ ≤ R ^ 3 := by
        intro τ
        have heq := congrArg τ h_orthogonal
        simp only [map_add, map_sum, map_mul, map_pow, map_zero] at heq
        have hb1 := kaehler_trace_equivalence_heights_valuations_kahler.root_norm_bound_trace_norm_and_integrality_bounds (τ sharp_mordell_instances) _ heq
        have hb2 : ∑ k : Fin n, ‖τ (aeval (fun I' => φ (ratio_def I')) (q (b' b) I l k))‖ ≤ N * R := by
          calc ∑ k : Fin n, ‖τ (aeval (fun I' => φ (ratio_def I')) (q (b' b) I l k))‖
              ≤ ∑ _k : Fin n, ((n + 1 : ℝ) ^ card (Fin s → σ ⊕ Fin r)) * R := Finset.sum_le_sum fun k _ => by
                have := kaehler_trace_equivalence_heights_valuations_kahler.aeval_norm_bound_by_weighted_norm (q (b' b) I l k) (hW.1 _ _ _ _) Y (hq _ _ _ _) τ h_r_nonneg
                  (fun x hx => hconj x hx τ) ratio_def hρ
                exact_mod_cast this
            _ = n * ((n + 1 : ℝ) ^ card (Fin s → σ ⊕ Fin r)) * R := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
            _ ≤ N * R := mul_le_mul_of_nonneg_right hcard h_r_nonneg
        have h3 : (N : ℝ) * R ≤ R * R := mul_le_mul_of_nonneg_right h_reduction_bound h_r_nonneg
        have h4 : 1 + R * R ≤ R ^ 3 := by nlinarith
        linarith
      calc |(((K : ℚ) * Algebra.trace ℚ E (ω' b * sharp_mordell_instances) : ℚ) : ℝ)|
          = K * |((Algebra.trace ℚ E (ω' b * sharp_mordell_instances) : ℚ) : ℝ)| := by push_cast; rw [abs_mul, Nat.abs_cast]
        _ ≤ R ^ (N * (N + 1)) * (N * (R ^ N * R ^ 3)) :=
            mul_le_mul k_div_r_nonneg (trace_inequality _ _ (pow_nonneg h_r_nonneg _) (pow_nonneg h_r_nonneg _) (h_bounded_and_integral b).1 h_norm_bound_13) (abs_nonneg _)
              (pow_nonneg h_r_nonneg _)
        _ ≤ R ^ (N * (N + 1)) * (R * (R ^ N * R ^ 3)) := by gcongr
        _ = R ^ (N * (N + 1) + N + 4) := by ring
        _ ≤ m₁ := Nat.le_ceil _
    | some p =>
      have : Fact (p : ℕ).Prime := ⟨p.2⟩
      simp only [weighted_norm_adelic_transcendence_setup, Option.elim, Nat.cast_one, one_mul]
      have padic_norm_le_one : ∀ I', padicNorm p (ratio_def I') ≤ 1 := by
        intro I'
        have h' := hmax I'
        simp only [weighted_norm_adelic_transcendence_setup, Option.elim] at h'
        have h'' : padicNorm p (𝒮.det_update_col_def c t ϑ I') ≤ padicNorm p (𝒮.det_update_col_def c t ϑ I) := by exact_mod_cast h'
        rw [h_ratio, padicNorm.div, div_le_one (lt_of_le_of_ne (padicNorm.nonneg _) (padicNorm.nonzero exists_orthogonal_nilpotent_element).symm)]
        exact h''
      set β : ℕ := ∏ I', (ratio_def I').den with h_degree_bound_31
      have hβ : padicNorm p ((β ^ n : ℕ) : ℚ) = 1 := by
        have := (padicNorm.int_eq_one_iff (p := p) ((β ^ n : ℕ) : ℤ)).2 (by
          intro hdvd
          have h_coeff_eq_9 : (p : ℕ) ∣ β ^ n := Int.natCast_dvd_natCast.1 hdvd
          have prime_dvd_pow := (Nat.Prime.prime p.2).dvd_of_dvd_pow h_coeff_eq_9
          obtain ⟨I', -, hI'⟩ := ((Nat.Prime.prime p.2).dvd_finsetProd_iff _).1 prime_dvd_pow
          have h2' := kaehler_trace_equivalence_heights_valuations_kahler.padic_norm_denominator_coprime (padic_norm_le_one I')
          rw [padicNorm.int_eq_one_iff] at h2'
          exact h2' (Int.natCast_dvd_natCast.2 hI'))
        simpa using this
      set μ : E := ((β : ℕ) : E) ^ n * D₀ with hμ
      have h_ce_upper : ∀ k, IsIntegral ℤ (μ * aeval (fun I' => φ (ratio_def I')) (q (b' b) I l k)) := fun k =>
        kaehler_trace_equivalence_heights_valuations_kahler.evaluated_polynomial_integrality _ (hW.1 _ _ _ _) Y (hq _ _ _ _) D₀ integral_mul ratio_def
      have h_is_integral_13 : IsIntegral ℤ μ := ((nat_cast_is_integral_number_field_approximation_and_witt_vectors _).pow _).mul (nat_cast_is_integral_number_field_approximation_and_witt_vectors _)
      have h_is_integral_25 : IsIntegral ℤ (μ * sharp_mordell_instances) := by
        refine kaehler_trace_equivalence_heights_valuations_kahler.isIntegral_of_eval_eq_zero (μ * sharp_mordell_instances)
          (fun k => μ ^ (n - 1 - k) * (μ * aeval (fun I' => φ (ratio_def I')) (q (b' b) I l k)))
          (fun k => (h_is_integral_13.pow _).mul (h_ce_upper k)) ?_
        have e : (μ * sharp_mordell_instances) ^ n + ∑ k : Fin n, μ ^ (n - 1 - k) * (μ * aeval (fun I' => φ (ratio_def I')) (q (b' b) I l k)) *
            (μ * sharp_mordell_instances) ^ (k : ℕ) = μ ^ n * (sharp_mordell_instances ^ n + ∑ k : Fin n, aeval (fun I' => φ (ratio_def I')) (q (b' b) I l k) *
              sharp_mordell_instances ^ (k : ℕ)) := by
          rw [mul_add, Finset.mul_sum, mul_pow]
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          have hk := k.2
          rw [show μ ^ n = μ ^ (n - 1 - k) * μ * μ ^ (k : ℕ) by
            rw [← pow_succ, ← pow_add]; congr 1; omega]
          ring
        rw [e, h_orthogonal, mul_zero]
      obtain ⟨m, hm⟩ := kaehler_trace_equivalence_heights_valuations_kahler.trace_is_integer_trace_norm_and_integrality_bounds ((h_bounded_and_integral b).2.mul h_is_integral_25)
      have hX : ((β ^ n : ℕ) : ℚ) * (K * Algebra.trace ℚ E (ω' b * sharp_mordell_instances)) = m := by
        rw [hm, show (D₀ : E) ^ N * ω' b * (μ * sharp_mordell_instances) = ((β ^ n * K : ℕ) : E) * (ω' b * sharp_mordell_instances) by
          rw [hμ, hK]; push_cast; ring, kaehler_trace_equivalence_heights_valuations_kahler.trace_nat_scalar_mul]
        push_cast
        ring
      have hpn : padicNorm p (K * Algebra.trace ℚ E (ω' b * sharp_mordell_instances)) ≤ 1 := by
        have := padicNorm.of_int (p := p) m
        rw [← hX, padicNorm.mul, hβ, one_mul] at this
        exact this
      exact_mod_cast hpn

end bounded_height_framework.V.four_distinct_indices
