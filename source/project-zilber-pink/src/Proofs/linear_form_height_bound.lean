module
public import Proofs.modified_derivative_jacobian
public import Proofs.mv_polynomial_l1_norm

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.iterate_growth_bounds_3.linear_form_height_main
open MvPolynomial NumberField diophantine_approximation_height_bounds bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.four_distinct_indices
open bounded_height_framework.V.adelic_transcendence_setup (weighted_norm_adelic_transcendence_setup)
open Fintype (card)

variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ}

omit [Fintype σ] [DecidableEq σ] in
theorem polynomial_evaluation_linear_form {S : Type} [Field S] (𝒮 : structure_quotient_projection_lift γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)
    (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    ∃ D : γ ⊕ Fin s → S, ∀ z, 𝒮.sc_bound_coefficient c t ϑ z f = ∑ k, z k * D k := by
  refine ⟨fun k => poly_eval_via_split_hom c t ϑ (f.sum fun n b => Polynomial.monomial n (pderiv k b)) -
    poly_eval_via_split_hom c t ϑ (Polynomial.derivative f) * poly_eval_via_split_hom c t ϑ (𝒮.W.sum fun n b => Polynomial.monomial n (pderiv k b)) /
      poly_eval_via_split_hom c t ϑ (Polynomial.derivative 𝒮.W), fun z => ?_⟩
  simp only [structure_quotient_projection_lift.sc_bound_coefficient, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

omit [Fintype σ] [DecidableEq σ] in
theorem linear_in_finite_part {S : Type} [Field S] (𝒮 : structure_quotient_projection_lift γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)
    (l : σ ⊕ Fin r) : ∃ L : γ ⊕ Fin s → S, ∀ z, 𝒮.partial_derivative_log_ratio c t ϑ z l = ∑ k, z k * L k := by
  obtain ⟨D, hD⟩ := polynomial_evaluation_linear_form 𝒮 c t ϑ (𝒮.A l)
  obtain ⟨D', hD'⟩ := polynomial_evaluation_linear_form 𝒮 c t ϑ 𝒮.B
  refine ⟨fun k => D k / poly_eval_via_split_hom c t ϑ (𝒮.A l) - D' k / poly_eval_via_split_hom c t ϑ 𝒮.B, fun z => ?_⟩
  simp only [structure_quotient_projection_lift.partial_derivative_log_ratio, hD, hD', Finset.sum_div, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

omit [Fintype σ] [DecidableEq σ] in
theorem sum_elim_split_linear_form_height_main {S : Type} [CommRing S] (L : γ ⊕ Fin s → S) (u : γ → S) (y : Fin s → S) :
    ∑ k, Sum.elim u y k * L k = ∑ k, u k * L (.inl k) + ∑ j, y j * L (.inr j) := by
  rw [Fintype.sum_sum_type]; rfl

theorem height_positive_nonzero (w : Option Nat.Primes) {q : ℚ} (hq : q ≠ 0) : 0 < weighted_norm_adelic_transcendence_setup w q := by
  rcases w with _ | p
  · simpa [weighted_norm_adelic_transcendence_setup] using hq
  · have : Fact p.1.Prime := ⟨p.2⟩
    simp only [weighted_norm_adelic_transcendence_setup, Option.elim]
    exact_mod_cast lt_of_le_of_ne (padicNorm.nonneg q) (padicNorm.nonzero hq).symm

theorem height_zero_linear_form_height_main (w : Option Nat.Primes) : weighted_norm_adelic_transcendence_setup w 0 = 0 := by
  rcases w with _ | p <;> simp [weighted_norm_adelic_transcendence_setup]

theorem opaque_large_main_theorem (𝓛 : system_data σ r) (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ)
    (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ) (h_extra_24 : 𝓛.shift_le_x x V A) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ)
    (hρ : ∀ i, 𝓛.ρ i = rename .inr (ρ i)) (𝒮 : structure_quotient_projection_lift γ 𝓛.s (σ ⊕ Fin r)) (c : γ → ℚ) (ϑ : ℚ)
    (hypothesis_name : 𝒮.submodule_finite_support_basis c (fun i => x (.inl (𝓛.e i))) ϑ = x)
    (hA : ∀ j l, 𝒮.partial_derivative_log_ratio c (fun i => x (.inl (𝓛.e i))) ϑ (Sum.elim 0 (Pi.single j 1)) l = A j l / x l)
    (z' : Fin (card σ) → γ → ℤ) (m₀ m₁ : ℕ) (h0 : 0 < m₀) (h1 : 0 < m₁) (Λ : ℝ) (hΛ : Real.log (m₀ * m₁) ≤ Λ)
    (h_deformation : 𝒮.bounded_basis_structure c (fun i => x (.inl (𝓛.e i))) ϑ fun b k => (z' b k : ℚ))
    (hdir : ∀ b, 𝒮.pderivative_vanishing_condition ρ c (fun i => x (.inl (𝓛.e i))) ϑ (fun k => z' b k) ∧ ∀ w I v,
        𝒮.next_lead_determinant c (fun i => x (.inl (𝓛.e i))) ϑ I ≠ 0 →
        (∀ I', weighted_norm_adelic_transcendence_setup w (𝒮.next_lead_determinant c (fun i => x (.inl (𝓛.e i))) ϑ I') ≤
          weighted_norm_adelic_transcendence_setup w (𝒮.next_lead_determinant c (fun i => x (.inl (𝓛.e i))) ϑ I)) →
        (∀ j, 𝒮.partial_derivative_log_ratio c (fun i => x (.inl (𝓛.e i))) ϑ (Sum.elim (fun k => z' b k) v) (I j) = 0) → ∀ l,
          weighted_norm_adelic_transcendence_setup w (m₀ * 𝒮.partial_derivative_log_ratio c (fun i => x (.inl (𝓛.e i))) ϑ (Sum.elim (fun k => z' b k) v) l) ≤
            w.elim (m₀ * m₁ : ℝ) fun _ => 1) :
    𝓛.sub_equiv_mapped_inductive x A (fun b l => x l * 𝒮.partial_derivative_log_ratio c (fun i => x (.inl (𝓛.e i))) ϑ
      (Sum.elim (fun k => (z' b k : ℚ)) 0) l) Λ := by
  set t : Fin 𝓛.s → ℚ := fun i => x (.inl (𝓛.e i)) with ht
  choose L hL using fun l => linear_in_finite_part 𝒮 c t ϑ l
  have hx := h_extra_24.ne_zero
  have a_jl_decomposition : ∀ j l, A j l = x l * L l (.inr j) := by
    intro j l
    have h := hA j l
    rw [hL, sum_elim_split_linear_form_height_main] at h
    simp [Pi.single_apply] at h
    rw [h, mul_div_cancel₀ _ (hx l)]
  have hsplit : ∀ (b : Fin (card σ)) (y : Fin 𝓛.s → ℚ) l,
      x l * 𝒮.partial_derivative_log_ratio c t ϑ (Sum.elim (fun k => (z' b k : ℚ)) 0) l + Matrix.vecMul y A l =
        x l * 𝒮.partial_derivative_log_ratio c t ϑ (Sum.elim (fun k => (z' b k : ℚ)) y) l := by
    intro b y l
    simp only [Matrix.vecMul, dotProduct, hL, sum_elim_split_linear_form_height_main, a_jl_decomposition, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero, mul_add]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h_det_formula : ∀ I, 𝒮.next_lead_determinant c t ϑ I = (∏ i, (x (I i))⁻¹) * (A.submatrix id I).det := by
    intro I
    rw [← Matrix.det_mul_row]
    simp only [structure_quotient_projection_lift.next_lead_determinant]
    congr 1
    ext j i
    simp [hA, Matrix.submatrix, div_eq_inv_mul]
  have hI₀ : 𝒮.next_lead_determinant c t ϑ (fun i => .inl (𝓛.e i)) ≠ 0 := by
    have house_one_le_one_house_function_and_theta_polynomials : A.submatrix id (fun i => .inl (𝓛.e i)) = 1 := by
      ext j i
      simp [Matrix.one_apply, h_extra_24.rational_independence_exponentiation]
    rw [h_det_formula, house_one_le_one_house_function_and_theta_polynomials, Matrix.det_one, mul_one]
    exact Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (hx _)
  refine ⟨fun b i => ?_, fun evaluate_over_D => ?_, m₀, m₁, h0, h1, hΛ, fun w => ?_⟩
  · have h := (hdir b).1 i
    simp only [hypothesis_name] at h
    rw [← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hρ i, pderiv_rename Sum.inr_injective]
    simp [bounded_height_framework.V.eval_at_derivation, eval₂_rename, aeval_def, algebraMap_int_eq]
  · obtain ⟨y, y', h_eval_pair⟩ := h_deformation fun i => evaluate_over_D i / x (.inl i)
    refine ⟨y, y', fun i => ?_⟩
    have h := h_eval_pair i
    rw [hL, sum_elim_split_linear_form_height_main, div_eq_iff (hx _)] at h
    rw [h]
    simp only [Pi.add_apply, Matrix.vecMul, dotProduct, hL, sum_elim_split_linear_form_height_main, a_jl_decomposition, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Finset.sum_mul,
      Finset.mul_sum, add_mul]
    rw [add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => by ring
  · obtain ⟨I, -, h_max_valuation⟩ := Finset.exists_max_image Finset.univ (fun I => weighted_norm_adelic_transcendence_setup w (𝒮.next_lead_determinant c t ϑ I))
      ⟨_, Finset.mem_univ (fun i => Sum.inl (𝓛.e i))⟩
    have hI : 𝒮.next_lead_determinant c t ϑ I ≠ 0 := by
      intro house_zero_eq_zero_house_function_and_theta_polynomials
      have h := h_max_valuation _ (Finset.mem_univ (fun i => .inl (𝓛.e i)))
      simp only [house_zero_eq_zero_house_function_and_theta_polynomials, height_zero_linear_form_height_main] at h
      exact absurd h (not_le.2 (height_positive_nonzero w hI₀))
    refine ⟨I, fun differentiability_of_matrix_determinant => hI (by rw [h_det_formula, differentiability_of_matrix_determinant, mul_zero]), fun b y house_zero_eq_zero_house_function_and_theta_polynomials l => ?_⟩
    have key := (hdir b).2 w I y hI (fun I' => h_max_valuation I' (Finset.mem_univ _)) (fun j => ?_) l
    · simp only [Pi.add_apply] at key ⊢
      rwa [hsplit, mul_div_cancel_left₀ _ (hx l)]
    · have h := house_zero_eq_zero_house_function_and_theta_polynomials j
      simp only [Pi.add_apply] at h
      rw [hsplit] at h
      exact (mul_eq_zero.1 h).resolve_left (hx _)

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.iterate_growth_bounds_3.linear_form_height_main
