module
public import Proofs.witt_vector_monomial_eval
import Proofs.height_log_values

noncomputable section
namespace bounded_height_framework.V.four_distinct_indices
open entropy_decomposition_determinant NumberField Module diophantine_approximation_height_bounds Height bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
open bounded_height_framework.height_bound_implications.Core (auxiliary_polynomial_system_height_bound_transcendence)
open Fintype (card)

private theorem growth_lower_bound_cubic_power {a : ℕ} {G : ℕ → ℕ} (h : dominates_tower a G) (y : ℕ) :
    1000 * (y + 1) ^ 6 ≤ G y := by
  refine le_trans ?_ (h.2 y)
  unfold tower_growth_function_number_field_approximation_and_witt_vectors
  have pow_k_eq_16 : 16 ≤ (a + 10) ^ 2 :=
    (by norm_num : 16 = 4 ^ 2).trans_le (Nat.pow_le_pow_left (by omega) 2)
  calc 1000 * (y + 1) ^ 6 ≤ 2 ^ 10 * (y + 2) ^ 6 :=
        Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (by omega) 6)
    _ ≤ (y + 2) ^ 10 * (y + 2) ^ 6 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 10)
    _ = (y + 2) ^ 16 := by ring
    _ ≤ (a + y + 2) ^ 16 := Nat.pow_le_pow_left (by omega) 16
    _ ≤ (a + y + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) pow_k_eq_16

private theorem growth_lower_bound_linear_field_jacobian_criterion_main {a : ℕ} {G : ℕ → ℕ} (h : dominates_tower a G) (y : ℕ) : a + y + 2 ≤ G y :=
  le_trans (Nat.le_self_pow (by positivity) _) (h.2 y)

private theorem iterate_monotone_teichmuller_lift_construction_3 {a : ℕ} {G : ℕ → ℕ} (h : dominates_tower a G) {i j : ℕ} (hij : i ≤ j)
    (x : ℕ) :
    G^[i] x ≤ G^[j] x := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (le_trans (by omega : G^[j] x ≤ a + G^[j] x + 2) (growth_lower_bound_linear_field_jacobian_criterion_main h _))

private theorem valuation_inverse_product_le_one {F Φ : Type} [Field F] (ν : F → ℝ)
    (hmul : ∀ x z, ν (x * z) = ν x * ν z) (hnn : ∀ x, 0 ≤ ν x) (house_one_le_one_house_function_and_theta_polynomials : ν 1 = 1) (v : Φ → F)
    (inv : Φ → Φ) (hinv : ∀ f, v f * v (inv f) = 1) (y : Φ)
    (hy : ∀ f, ν (v f) ≤ ν (v y)) (o : Option Φ) : ν (o.elim 1 v * v (inv y)) ≤ 1 := by
  have h1 : ν (v y) * ν (v (inv y)) = 1 := by rw [← hmul, hinv, house_one_le_one_house_function_and_theta_polynomials]
  have h2 := hy (inv y)
  have h0 := hnn (v (inv y))
  have hy1 : 1 ≤ ν (v y) := by nlinarith [hnn (v y)]
  cases o with
  | none =>
    rw [Option.elim_none, one_mul]
    nlinarith
  | some o =>
    rw [Option.elim_some, hmul]
    calc ν (v o) * ν (v (inv y)) ≤ ν (v y) * ν (v (inv y)) := mul_le_mul_of_nonneg_right (hy o) h0
      _ = 1 := h1

private theorem real_inequality_z_le_rho_J {X Y ρ z J : ℝ} (hX : 0 < X) (hXY : X ≤ Y) (hρ : 1 ≤ X * ρ)
    (hz : 0 ≤ z) (left_kernel_of_one_minus_eps : Y * z ≤ J) : z ≤ ρ * J := by
  have h_delta_bound_3 : 0 ≤ ρ := (pos_of_mul_pos_right (by linarith) hX.le).le
  calc z = 1 * z := (one_mul z).symm
    _ ≤ (X * ρ) * z := mul_le_mul_of_nonneg_right hρ hz
    _ ≤ (Y * ρ) * z := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hXY h_delta_bound_3) hz
    _ = ρ * (Y * z) := by ring
    _ ≤ ρ * J := mul_le_mul_of_nonneg_left left_kernel_of_one_minus_eps h_delta_bound_3

private theorem ht_nonneg_height_degree_bounds_3 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ diophantine_approximation_height_bounds.ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem ht_sub_le {F : Type} [Field F] [NumberField F] (x y : F) :
    diophantine_approximation_height_bounds.ht (x - y) ≤ Real.log 2 + diophantine_approximation_height_bounds.ht x + diophantine_approximation_height_bounds.ht y := by
  have hD : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := logHeight₁_sub_le x y
  rw [totalWeight_eq_finrank] at h
  unfold diophantine_approximation_height_bounds.ht
  rw [show Real.log 2 + logHeight₁ x / finrank ℚ F + logHeight₁ y / finrank ℚ F =
      (finrank ℚ F * Real.log 2 + logHeight₁ x + logHeight₁ y) / finrank ℚ F by field_simp]
  gcongr

private theorem matrix_degree_monotone {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ}
    {𝓜 : auxiliary_polynomial_system_height_bound_transcendence γ s Φ B} {g g₁ : ℕ} (h : system_size_bound g 𝓜) (hg : g ≤ g₁) : system_size_bound g₁ 𝓜 := by
  have hb : ∀ {σ : Type} {P : MvPolynomial σ ℤ}, bounded_height_number_field_structure g P → bounded_height_number_field_structure g₁ P := fun hP =>
    ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩
  have hp : ∀ {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)}, bounded_univariate_poly_of_mv g q → bounded_univariate_poly_of_mv g₁ q :=
    fun hq =>
    ⟨hq.1.trans hg, fun k => hb (hq.2 k)⟩
  exact ⟨h.1.trans hg, hb h.2.1, hp h.2.2.1, fun f => hp (h.2.2.2.1 f), fun β => hb (h.2.2.2.2 β)⟩

private theorem upward_closed_field_jacobian_criterion_main_3 {γ ι ζ φ : Type} {𝒜 : bounded_height_framework.V.abelian_data γ ι ζ φ} {g g₁ : ℕ}
    (h : is_good_parameter g 𝒜) (hg : g ≤ g₁) : is_good_parameter g₁ 𝒜 := by
  have hb : ∀ {σ : Type} {P : MvPolynomial σ ℤ}, bounded_height_number_field_structure g P → bounded_height_number_field_structure g₁ P := fun hP =>
    ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩
  have hp : ∀ {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)}, bounded_univariate_poly_of_mv g q → bounded_univariate_poly_of_mv g₁ q :=
    fun hq =>
    ⟨hq.1.trans hg, fun k => hb (hq.2 k)⟩
  exact ⟨hb h.1, hp h.2.1, fun f i => hp (h.2.2.1 f i), fun f => hp (h.2.2.2 f)⟩

private theorem upward_closed_field_jacobian_criterion_main_4 {Φ η ψ ζ : Type} [Fintype η] [Fintype ψ] [Fintype ζ]
    {𝒞 : computation_structure Φ η ψ ζ} {g g₁ : ℕ} (h : 𝒞.has_nat_size g) (hg : g ≤ g₁) : 𝒞.has_nat_size g₁ :=
  ⟨h.1.trans hg, fun f j => ⟨(h.2 f j).1.trans hg, fun i μ hμ => ((h.2 f j).2 i μ hμ).trans hg⟩⟩

public theorem height_bound_implication_public : implication_from_number_field_approximation_and_witt_vectors_6 := by
  intro sizes a G G' step family cover product γ Φ η ψ ζ _ _ _ _ _ s 𝓜 I 𝒞 n g Q hvalid hsize hs hn
    hgen F _ _ hdim J c t ϑ v u f₀ f₁ left_kernel_of_one_minus_eps h_extra_19 hI existence_special_eigenvector frame_derivative_formula hu hinf hfin horder
  have h_growth_axioms := step.1
  set d := finrank ℚ F with d_finrank
  obtain ⟨D, h_remaining_17, hD⟩ := family γ Φ η ψ ζ s 𝓜 I 𝒞 n g hvalid hn (by omega)
  set b : ℕ := g * (D * g ^ 2 * d + 1) with b_def_2
  obtain ⟨card_option_le, -⟩ := hvalid.2.2
  have card_eq_n := hsize.1
  set N := G g with hN
  have h_g_le_n : g ≤ N := (by omega : g ≤ a + g + 2).trans (growth_lower_bound_linear_field_jacobian_criterion_main h_growth_axioms g)
  have haN : a ≤ N := (by omega : a ≤ a + g + 2).trans (growth_lower_bound_linear_field_jacobian_criterion_main h_growth_axioms g)
  have term_kwanss : d ≤ N + 1 := by omega
  have h_b_le_n : b ≤ 2 * (N + 1) ^ 6 := by
    have h1 : b ≤ (N + 1) * ((N + 1) * (N + 1) ^ 2 * (N + 1) + (N + 1) ^ 5) := by
      rw [b_def_2]
      gcongr
      · omega
      · omega
      · omega
      · exact Nat.one_le_pow _ _ (by omega)
    have h5 : (N + 1) ^ 5 ≤ (N + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : (N + 1) * ((N + 1) * (N + 1) ^ 2 * (N + 1) + (N + 1) ^ 5) =
        (N + 1) ^ 5 + (N + 1) ^ 6 := by ring
    omega
  have n_le_iterate_2 : N + 1 ≤ (N + 1) ^ 6 := Nat.le_self_pow (by norm_num) _
  have hg₁ : g + b + D ≤ G N := by
    have := growth_lower_bound_cubic_power h_growth_axioms N
    omega
  set M := G (G N) with hM
  have g_le_n : G N ≤ M := (by omega : G N ≤ a + G N + 2).trans (growth_lower_bound_linear_field_jacobian_criterion_main h_growth_axioms _)
  set E := G (g + b) with hE
  have h_e_le_m : E ≤ M := h_growth_axioms.1 (by omega)
  have h_witt_in_filter : g < E := (by omega : g < a + (g + b) + 2).trans_le (growth_lower_bound_linear_field_jacobian_criterion_main h_growth_axioms _)
  set g' := G M with hg'
  have growth_lower_bound : M + a + 2 ≤ g' := (by omega : M + a + 2 ≤ a + M + 2).trans (growth_lower_bound_linear_field_jacobian_criterion_main h_growth_axioms _)
  have h_growth_lower := growth_lower_bound_cubic_power h_growth_axioms M
  have m_le_m_sq : M * M ≤ (M + 1) ^ 6 := by
    calc M * M ≤ (M + 1) ^ 2 := by nlinarith
      _ ≤ (M + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
  have h_card_bound_45 : card ψ * card Φ ≤ M * M := Nat.mul_le_mul (by omega) (by omega)
  have log_height_upper_bound_height_bounds_and_monotonicity : E + E + card γ + card η + card (ζ ⊕ Option Φ) + card (ψ × Φ) ≤ g' := by
    rw [Fintype.card_sum, Fintype.card_option, Fintype.card_prod]
    have : M + 1 ≤ (M + 1) ^ 6 := Nat.le_self_pow (by norm_num) _
    omega
  have h_g_le_g_prime : G g' ≤ G' g := by
    have mul_le_mul_bound_2 := iterate_monotone_teichmuller_lift_construction_3 h_growth_axioms (by norm_num : 5 ≤ 9) g
    exact mul_le_mul_bound_2.trans (step.2 g)
  have h_e_le_g : E ≤ G' g := by
    have q_pow_scaled_lambda : G^[3] g ≤ G^[9] g := iterate_monotone_teichmuller_lift_construction_3 h_growth_axioms (by norm_num) g
    exact h_e_le_m.trans (q_pow_scaled_lambda.trans (step.2 g))
  obtain ⟨𝒜, hcov, jacobian_nondegenerate, h_auxiliary, h_cone_admissibility⟩ := cover γ Φ η ψ ζ s 𝓜 𝒞 b D (g + b + D)
    (matrix_degree_monotone hvalid.2.2 (by omega)) (upward_closed_field_jacobian_criterion_main_4 hsize (by omega)) (by omega)
  have hcov' : is_good_parameter g' 𝒜 := upward_closed_field_jacobian_criterion_main_3 hcov ((h_growth_axioms.1 hg₁).trans (by omega))
  have h_decomposition_3 : ∀ (p : ℕ) [Fact p.Prime], E < p → ∀ c', complex_algebraic_independence_condition I c' → decomposition_existence_property 𝒜 p n E E c' :=
    fun p _ hp c' hc' => h_auxiliary p n E c' (hD b p hp c' hc' (hgen p (h_witt_in_filter.trans hp) c' hc'))
  set C : ℝ := 2 * g + 1 with h_c_def_2
  have hC : C ≤ (g' : ℝ) := by
    have : 2 * g + 1 ≤ g' := by omega
    rw [h_c_def_2]; exact_mod_cast this
  have h_q_plus_one_bound : (0 : ℝ) < (Q : ℝ) + 1 := by positivity
  obtain ⟨ρ, hρ, h_product_result⟩ :=
    product γ (Fin s) η (ζ ⊕ Option Φ) (ψ × Φ) 𝒜 I n E E d g' Q 1 C ((Q : ℝ) + 1)⁻¹
    trivial hn (by rw [Fintype.card_fin]; omega) (jacobian_nondegenerate I hvalid.1) h_decomposition_3 log_height_upper_bound_height_bounds_and_monotonicity hcov'
    (by rw [mul_one]; exact_mod_cast (by omega : 1 ≤ g')) hC
    (le_of_eq (mul_inv_cancel₀ h_q_plus_one_bound.ne').symm)
  obtain ⟨-, hinv, bounded_integral_power_and_root, -, -⟩ := hvalid.1 F c t ϑ v hI existence_special_eigenvector.1 existence_special_eigenvector.2.1 existence_special_eigenvector.2.2
  obtain ⟨a₁, a₂, _b₁, _e₁, hcomp⟩ := hvalid.2.1
  have h_threshold_pos : v a₁ - v a₂ = ϑ := (hcomp F c t ϑ v hI existence_special_eigenvector.1 existence_special_eigenvector.2.1 existence_special_eigenvector.2.2).1
  have cons_le_sum_pairs : ∀ f, v f ≠ 0 := fun f h0 => by
    have h1 := hinv f
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have h_defect_nonzero : ∀ f, 𝒞.modified_energy_functional v u f ≠ 0 := fun f => mul_ne_zero (cons_le_sum_pairs _) (Units.ne_zero _)
  obtain ⟨hD0, h_w_nonneg, hz, hβ⟩ := h_cone_admissibility F c t ϑ v u existence_special_eigenvector
  set x : Fin s ⊕ η → F := Sum.elim t fun j => (u j : F) with hx
  have hmax : ∀ ν : F → ℝ, ∃ y : Φ, ∀ f, ν (v f) ≤ ν (v y) := fun ν => by
    obtain ⟨y, -, hy⟩ :=
      Finset.exists_max_image Finset.univ (fun f => ν (v f)) ⟨a₁, Finset.mem_univ _⟩
    exact ⟨y, fun f => hy f (Finset.mem_univ _)⟩
  choose y₀ hy₀ using fun w : InfinitePlace F => hmax w
  choose y₁ hy₁ using fun w : FinitePlace F => hmax w
  let a' : InfinitePlace F → ψ × Φ := fun w => (f₀ w, y₀ w)
  let b' : FinitePlace F → ψ × Φ := fun w => (f₁ w, y₁ w)
  have hL : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg
    (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero (K := F)))
  have card_lower_bound_3 : (1 : ℝ) ≤ (Q : ℝ) + 2 := by linarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]
  have h_r_bound_le_qy : (1 : ℝ) ≤ ((Q : ℝ) + 2) ^ G' g := one_le_pow₀ card_lower_bound_3
  have hJ1 : 1 ≤ J := by
    have := one_le_mul_of_one_le_of_one_le h_r_bound_le_qy
      (by linarith : (1 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
    linarith
  have j_squared_eq_neg_one : 0 ≤ J := by linarith
  have h_log_height_nonneg_4 : (0 : ℝ) < ((Q : ℝ) + 2) ^ G g' := by positivity
  have hXY : ((Q : ℝ) + 2) ^ G g' ≤ ((Q : ℝ) + 2) ^ G' g := pow_le_pow_right₀ card_lower_bound_3 h_g_le_g_prime
  have moller_character_formula : (0 : ℝ) < d := by rw [d_finrank]; exact_mod_cast Module.finrank_pos
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have gj_nonneg : (g : ℝ) * J ≤ C * J := mul_le_mul_of_nonneg_right (by rw [h_c_def_2]; linarith) j_squared_eq_neg_one
  have h_log_height_lower_bound : 1 * J ≤ logarithmic_height_sum_diophantine_approximation_framework_2 (fun f => poly_eval_via_split_hom c x ϑ (𝒜.β f) / ring_hom_from_pq c x 𝒜.D) a' b' := by
    have h_sum_elim_eq_2 : (fun f => poly_eval_via_split_hom c x ϑ (𝒜.β f) / ring_hom_from_pq c x 𝒜.D) =
        fun f : ψ × Φ => 𝒞.modified_energy_functional v u f.1 ^ b * v f.2 ^ D := funext fun f => by rw [hβ f]; rfl
    rw [h_sum_elim_eq_2, height_bound_assembly.height_mul_additivity (fun f : ψ × Φ => 𝒞.modified_energy_functional v u f.1) (fun f => v f.2)
      (fun f => h_defect_nonzero _) (fun f => cons_le_sum_pairs _) b D a' b']
    have hS : logarithmic_height_sum_diophantine_approximation_framework_2 (fun f : ψ × Φ => 𝒞.modified_energy_functional v u f.1) a' b' = logarithmic_height_sum_diophantine_approximation_framework_2 (𝒞.modified_energy_functional v u) f₀ f₁ := rfl
    have hT : -(∑ f, logHeight₁ (v f)) ≤ logarithmic_height_sum_diophantine_approximation_framework_2 (fun f : ψ × Φ => v f.2) a' b' := by
      have := height_bound_assembly.height_upper_bound_height_bound_assembly sizes v cons_le_sum_pairs y₀ y₁
      change -(∑ f, logHeight₁ (v f)) ≤
        -(∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (v (y₀ w))) +
          ∑ᶠ w : FinitePlace F, Real.log (w (v (y₁ w))))
      linarith
    have hH : ∑ f, logHeight₁ (v f) ≤ g * (d * (g * J)) := by
      have hf : ∀ f, logHeight₁ (v f) ≤ d * (g * J) := fun f => by
        have h1 := frame_derivative_formula f
        rw [diophantine_approximation_height_bounds.ht, ← d_finrank, div_le_iff₀ moller_character_formula] at h1
        linarith
      calc ∑ f, logHeight₁ (v f) ≤ ∑ _f : Φ, (d : ℝ) * (g * J) := Finset.sum_le_sum fun f _ => hf f
        _ = card Φ * (d * (g * J)) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ g * (d * (g * J)) := by
          have : (card Φ : ℝ) ≤ g := by exact_mod_cast (by omega : card Φ ≤ g)
          exact mul_le_mul_of_nonneg_right this (by positivity)
    rw [hS]
    have h_ceil_bound_3 : (b : ℝ) = g * (D * g ^ 2 * d + 1) := by rw [b_def_2]; push_cast; ring
    have hK : (0 : ℝ) ≤ D * g ^ 2 * d := by positivity
    have h1 : (D * g ^ 2 * d + 1) * J ≤ (b : ℝ) * logarithmic_height_sum_diophantine_approximation_framework_2 (𝒞.modified_energy_functional v u) f₀ f₁ := by
      rw [h_ceil_bound_3]
      calc ((D : ℝ) * g ^ 2 * d + 1) * J
          ≤ (D * g ^ 2 * d + 1) * (g * logarithmic_height_sum_diophantine_approximation_framework_2 (𝒞.modified_energy_functional v u) f₀ f₁) :=
            mul_le_mul_of_nonneg_left horder (by linarith)
        _ = g * (D * g ^ 2 * d + 1) * logarithmic_height_sum_diophantine_approximation_framework_2 (𝒞.modified_energy_functional v u) f₀ f₁ := by ring
    have h2 : -((D : ℝ) * (g * (d * (g * J)))) ≤ D * logarithmic_height_sum_diophantine_approximation_framework_2 (fun f : ψ × Φ => v f.2) a' b' := by
      have := mul_le_mul_of_nonneg_left (hT.trans' (neg_le_neg hH)) (Nat.cast_nonneg D)
      linarith
    have h3 : (D : ℝ) * (g * (d * (g * J))) = D * g ^ 2 * d * J := by ring
    have h4 : ((D : ℝ) * g ^ 2 * d + 1) * J = D * g ^ 2 * d * J + J := by ring
    linarith
  have hdisc : 1 + Real.log |(discr F : ℝ)| ≤ ρ * J := real_inequality_z_le_rho_J h_log_height_nonneg_4 hXY hρ (by linarith) left_kernel_of_one_minus_eps
  have h_rho_lower_bound : ∀ j, diophantine_approximation_height_bounds.ht (c j) ≤ ρ * J :=
    fun j => real_inequality_z_le_rho_J h_log_height_nonneg_4 hXY hρ (ht_nonneg_height_degree_bounds_3 _) (h_extra_19 j)
  have hxC : ∀ l, diophantine_approximation_height_bounds.ht (x l) ≤ C * J := by
    rintro (i | j)
    · change diophantine_approximation_height_bounds.ht (t i) ≤ C * J
      rw [← bounded_integral_power_and_root i]
      exact (frame_derivative_formula _).trans gj_nonneg
    · exact (hu j).trans gj_nonneg
  have h_height_bound_19 : diophantine_approximation_height_bounds.ht ϑ ≤ C * J := by
    rw [← h_threshold_pos]
    have h1 := ht_sub_le (v a₁) (v a₂)
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have h3 := frame_derivative_formula a₁
    have h4 := frame_derivative_formula a₂
    rw [h_c_def_2]
    linarith
  have beta_ne_zero : ∀ f, poly_eval_via_split_hom c x ϑ (𝒜.β f) ≠ 0 := by
    intro f h0
    have h1 := hβ f
    rw [h0, zero_div] at h1
    exact mul_ne_zero (pow_ne_zero _ (h_defect_nonzero f.1)) (pow_ne_zero _ (cons_le_sum_pairs f.2)) h1.symm
  have h_frobenius : ∀ (w : FinitePlace F) i, w (poly_eval_via_split_hom c x ϑ (𝒜.z (b' w) i) / ring_hom_from_pq c x 𝒜.D) ≤ 1 := by
    intro w i
    rw [hz (b' w) i]
    rcases i with i | o
    · exact hfin w i
    · exact valuation_inverse_product_le_one (fun z => w z) (map_mul w) (apply_nonneg w) (map_one w) v 𝓜.inv
        hinv (y₁ w) (hy₁ w) o
  have h_main_16 :
      ∀ (w : InfinitePlace F) i, w (poly_eval_via_split_hom c x ϑ (𝒜.z (a' w) i) / ring_hom_from_pq c x 𝒜.D) ≤ 1 := by
    intro w i
    rw [hz (a' w) i]
    rcases i with i | o
    · exact hinf w i
    · exact valuation_inverse_product_le_one (fun z => w z) (map_mul w) (apply_nonneg w) (map_one w) v 𝓜.inv
        hinv (y₀ w) (hy₀ w) o
  obtain ⟨H, h_alg_indep_apply, total_coeff_degree, h_deg, homogeneous_form_eval_diophantine_approximation_main_2⟩ :=
    h_product_result F d_finrank.symm J c x ϑ a' b' hdisc hI h_rho_lower_bound hxC h_height_bound_19 hD0 h_w_nonneg beta_ne_zero h_frobenius h_main_16 h_log_height_lower_bound
  exact ⟨H, h_alg_indep_apply, total_coeff_degree.trans h_e_le_g, fun α => (h_deg α).trans_eq (inv_mul_eq_div _ _), homogeneous_form_eval_diophantine_approximation_main_2⟩

end bounded_height_framework.V.four_distinct_indices
