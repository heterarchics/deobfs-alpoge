module
public import Proofs.gaussian_theta_degree_bound
import Mathlib.NumberTheory.Height.NumberField

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open NumberField Height Module height_bound_roth_theorem

private lemma log_height_bounds_rational (q : ℚ) :
    Real.log q.den ≤ logHeight ![(1 : ℚ), q] ∧
      Real.log (max 1 |(q.num : ℝ)|) ≤ logHeight ![(1 : ℚ), q] := by
  have h : logHeight ![(1 : ℚ), q] = Real.log (max (q.num.natAbs : ℝ) q.den) := by
    rw [logHeight_swap, ← logHeight₁_eq_logHeight, Rat.logHeight₁_eq_log_max]
    push_cast
    rfl
  have hden : (1 : ℝ) ≤ q.den := by exact_mod_cast q.den_pos
  rw [h]
  constructor
  · exact Real.log_le_log (by linarith) (le_max_right _ _)
  · have habs : |(q.num : ℝ)| = (q.num.natAbs : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    have hmax : max 1 |(q.num : ℝ)| ≤ max (q.num.natAbs : ℝ) q.den := by
      rw [habs]
      exact max_le (hden.trans (le_max_right _ _)) (le_max_left _ _)
    exact Real.log_le_log (by positivity) hmax

private lemma log_height_mul_le_add_gaussian_theta_transformations_3 (a b : ℤ) : bounded_height_framework.negation_vector (a * b) ≤ bounded_height_framework.negation_vector a + bounded_height_framework.negation_vector b := by
  unfold bounded_height_framework.negation_vector
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) ?_
  push_cast
  rw [abs_mul]
  refine max_le ?_ ?_
  · nlinarith [le_max_left (1 : ℝ) |(a : ℝ)|, le_max_left (1 : ℝ) |(b : ℝ)|]
  · exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)

private lemma clear_rational_denominators {ι : Type} [Fintype ι] (c : ι → ℚ) (B : ℝ)
    (hc : ∀ i, logHeight ![(1 : ℚ), c i] ≤ B) :
    ∃ (n : ℤ) (N : ι → ℤ), 0 < n ∧ (∀ i, c i = (N i : ℚ) / n) ∧
      bounded_height_framework.negation_vector n ≤ Fintype.card ι * B ∧ ∀ i, bounded_height_framework.negation_vector (N i) ≤ (Fintype.card ι + 1) * B := by
  set n : ℤ := ∏ i, ((c i).den : ℤ) with n_def
  have hn : 0 < n := Finset.prod_pos fun i _ => by exact_mod_cast (c i).den_pos
  have hdvd : ∀ i, ((c i).den : ℤ) ∣ n := fun i => Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have log_le_log_height : bounded_height_framework.negation_vector n ≤ Fintype.card ι * B := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    unfold bounded_height_framework.negation_vector
    rw [abs_of_pos (by exact_mod_cast hn), max_eq_right hn1, n_def]
    push_cast
    rw [Real.log_prod (fun i _ => by have := (c i).den_pos; positivity)]
    calc ∑ i, Real.log ((c i).den : ℝ) ≤ ∑ _i : ι, B :=
          Finset.sum_le_sum fun i _ => (log_height_bounds_rational (c i)).1.trans (hc i)
      _ = Fintype.card ι * B := by simp
  refine ⟨n, fun i => (c i).num * (n / (c i).den), hn, fun i => ?_, log_le_log_height, fun i => ?_⟩
  · have h_denom_witness : (((c i).den : ℤ) : ℚ) ≠ 0 := by exact_mod_cast (c i).den_nz
    have quadratic_form_real_part_nonnegativity : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [Int.cast_mul, Int.cast_div (hdvd i) h_denom_witness]
    conv_lhs => rw [← Rat.num_div_den (c i)]
    field_simp
    push_cast
    ring
  · have hq : 0 < (n / (c i).den : ℤ) :=
      Int.ediv_pos_of_pos_of_dvd hn (by exact_mod_cast (c i).den_pos.le) (hdvd i)
    have hle : bounded_height_framework.negation_vector (n / (c i).den) ≤ bounded_height_framework.negation_vector n := by
      unfold bounded_height_framework.negation_vector
      refine Real.log_le_log (by positivity) (max_le_max le_rfl ?_)
      rw [abs_of_pos (by exact_mod_cast hq), abs_of_pos (by exact_mod_cast hn)]
      exact_mod_cast Int.ediv_le_self _ hn.le
    calc bounded_height_framework.negation_vector ((c i).num * (n / (c i).den))
        ≤ bounded_height_framework.negation_vector (c i).num + bounded_height_framework.negation_vector (n / (c i).den) := log_height_mul_le_add_gaussian_theta_transformations_3 _ _
      _ ≤ B + Fintype.card ι * B :=
          add_le_add ((log_height_bounds_rational (c i)).2.trans (hc i)) (hle.trans log_le_log_height)
      _ = (Fintype.card ι + 1) * B := by ring

private lemma integral_representation_gaussian_theta_transformations {K : Type} [Field K] [CharZero K] {m : ℕ} {θ α : K} {n : ℤ}
    {N : Fin m → ℤ} {c : Fin m → ℚ} (hα : α = ∑ k, (c k : K) * θ ^ (k : ℕ))
    (hc : ∀ k, c k = (N k : ℚ) / n) : is_rational_linear_combination θ n N α := by
  unfold is_rational_linear_combination
  rw [hα]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hc k]
  push_cast
  rfl

private def coeff_selector {𝒞 : Cone} {d₀ d' : ℕ} (n : ℤ)
    (N : Fin d' ⊕ Fin d' ⊕ Fin d₀ → ℤ) : height_bound_roth_theorem 𝒞 d₀ d' → ℤ
  | Sum.inr (Sum.inl (Sum.inl _)) => n
  | Sum.inr (Sum.inl (Sum.inr i)) => N i
  | _ => 0

private lemma finrank_le_of_algebra (L L' : Type) [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] : finrank ℚ L ≤ finrank ℚ L' :=
  LinearMap.finrank_le_finrank_of_injective (f := (algebraMap L L').toRatAlgHom.toLinearMap)
    (algebraMap L L').injective

private lemma log_height_bound_from_degree {F : Type} [Field F] [NumberField F] {d : ℕ} {C₀ J : ℝ}
    (left_kernel_of_one_minus_eps : 0 ≤ J) (hF : finrank ℚ F ≤ d) (x : F)
    (hx : logHeight ![(1 : F), x] / finrank ℚ F ≤ C₀ * (J + 1)) :
    logHeight ![(1 : F), x] ≤ d * max C₀ 0 * (J + 1) := by
  have hpos : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [div_le_iff₀ hpos] at hx
  have h1 : C₀ * (J + 1) ≤ max C₀ 0 * (J + 1) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
  have h2 : (0 : ℝ) ≤ max C₀ 0 * (J + 1) := mul_nonneg (le_max_right _ _) (by linarith)
  have hd : (finrank ℚ F : ℝ) ≤ d := by exact_mod_cast hF
  calc logHeight ![(1 : F), x] ≤ C₀ * (J + 1) * finrank ℚ F := hx
    _ ≤ max C₀ 0 * (J + 1) * finrank ℚ F := mul_le_mul_of_nonneg_right h1 hpos.le
    _ ≤ max C₀ 0 * (J + 1) * d := mul_le_mul_of_nonneg_left hd h2
    _ = d * max C₀ 0 * (J + 1) := by ring

private lemma coefficient_height_bound_gaussian_theta_transformations {d : ℕ} {C₀ C₁ J : ℝ} (left_kernel_of_one_minus_eps : 0 ≤ J)
    (hC₁ : ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ d →
      ∀ θ : L, IntermediateField.adjoin ℚ {θ} = ⊤ →
        (∀ k, logHeight ![(1 : ℚ), (minpoly ℚ θ).coeff k] ≤
          C₁ * (logHeight ![(1 : L), θ] + 1)) ∧
        ∀ α : L, ∃ c : Fin (finrank ℚ L) → ℚ, α = ∑ k, (c k : L) * θ ^ (k : ℕ) ∧
          ∀ k, logHeight ![(1 : ℚ), c k] ≤
            C₁ * (logHeight ![(1 : L), θ] + logHeight ![(1 : L), α] + 1))
    {F : Type} [Field F] [NumberField F] (hF : finrank ℚ F ≤ d) (θ α : F)
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (integral_generator : logHeight ![(1 : F), θ] / finrank ℚ F ≤ C₀ * (J + 1))
    (log_height_bound : logHeight ![(1 : F), α] / finrank ℚ F ≤ C₀ * (J + 1)) :
    ∃ c : Fin (finrank ℚ F) → ℚ, α = ∑ k, (c k : F) * θ ^ (k : ℕ) ∧
      ∀ k, logHeight ![(1 : ℚ), c k] ≤ max C₁ 0 * (2 * d * max C₀ 0 + 1) * (J + 1) := by
  obtain ⟨c, hc, hk⟩ := (hC₁ F hF θ hθ).2 α
  refine ⟨c, hc, fun k => (hk k).trans ?_⟩
  have e1 := log_height_bound_from_degree left_kernel_of_one_minus_eps hF θ integral_generator
  have e2 := log_height_bound_from_degree left_kernel_of_one_minus_eps hF α log_height_bound
  have n1 := logHeight_nonneg ![(1 : F), θ]
  have shift_two_3 := logHeight_nonneg ![(1 : F), α]
  have hM : (0 : ℝ) ≤ d * max C₀ 0 := mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)
  have hX : logHeight ![(1 : F), θ] + logHeight ![(1 : F), α] + 1 ≤
      (2 * d * max C₀ 0 + 1) * (J + 1) := by nlinarith
  calc C₁ * (logHeight ![(1 : F), θ] + logHeight ![(1 : F), α] + 1)
      ≤ max C₁ 0 * (logHeight ![(1 : F), θ] + logHeight ![(1 : F), α] + 1) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    _ ≤ max C₁ 0 * ((2 * d * max C₀ 0 + 1) * (J + 1)) :=
        mul_le_mul_of_nonneg_left hX (le_max_right _ _)
    _ = max C₁ 0 * (2 * d * max C₀ 0 + 1) * (J + 1) := by ring

private lemma monotone_bound_substitution_gaussian_theta_transformations {x J : ℝ} {C₀ N : ℕ} (left_kernel_of_one_minus_eps : 0 ≤ J) (hC : C₀ ≤ N)
    (hx : x ≤ C₀ * (J + 1)) : x ≤ N * (J + 1) :=
  hx.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hC) (by linarith))

private lemma computable_polynomial_composition_gaussian_theta_transformations_2 {F₁ : ℕ → ℕ} (hF₁ : Computable F₁) :
    Computable fun N : ℕ => (3 * N + 1) * (F₁ N * (2 * N * N + 1)) := by
  have h3 : Computable fun N : ℕ => 3 * N + 1 :=
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) Primrec.id)
      (Primrec.const 1)).to_comp
  have h2 : Computable fun N : ℕ => 2 * N * N + 1 :=
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2)
      Primrec.id) Primrec.id) (Primrec.const 1)).to_comp
  exact Primrec.nat_mul.to_comp.comp h3 (Primrec.nat_mul.to_comp.comp hF₁ h2)

theorem main_theorem_conjecture_b_holds : conjecture_b_gaussian_theta_transformations := by
  rintro ⟨F₁, w_field, hF₁⟩
  refine ⟨fun N => (3 * N + 1) * (F₁ N * (2 * N * N + 1)), computable_polynomial_composition_gaussian_theta_transformations_2 w_field, ?_⟩
  intro 𝒞 N g d K C₀ a₀ α _ _ term_vaptzo _ h_cover L L' _ _ _ _ _ t y D nonvanishing_product_condition_index_type cone_satisfaction_2 hD h_last_hyp_3 h1 h2 h3 h4
  have left_kernel_of_one_minus_eps : 0 ≤ normalized_log_height_gaussian_theta_transformations_2 t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  have h_finrank_pos_6 : finrank ℚ L' ≤ N := cone_satisfaction_2.1.trans term_vaptzo
  have tower_degree_lower_bound : finrank ℚ L ≤ N := (finrank_le_of_algebra L L').trans h_finrank_pos_6
  have h_coeff_eq_9 := monotone_bound_substitution_gaussian_theta_transformations left_kernel_of_one_minus_eps h_cover h1
  have h2' := monotone_bound_substitution_gaussian_theta_transformations left_kernel_of_one_minus_eps h_cover h2
  have h_g3_fixed := monotone_bound_substitution_gaussian_theta_transformations left_kernel_of_one_minus_eps h_cover h3
  have h_a4_ne_zero := monotone_bound_substitution_gaussian_theta_transformations left_kernel_of_one_minus_eps h_cover h4
  have hC₁ := hF₁ N N le_rfl
  set B := max (F₁ N : ℝ) 0 * (2 * N * max (N : ℝ) 0 + 1) * (normalized_log_height_gaussian_theta_transformations_2 t + 1) with filter_set
  have hB : 0 ≤ B := by
    have : (0 : ℝ) ≤ N * max (N : ℝ) 0 := mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)
    exact mul_nonneg (mul_nonneg (le_max_right _ _) (by linarith)) (by linarith)
  obtain ⟨c₁, hc₁, hk₁⟩ := coefficient_height_bound_gaussian_theta_transformations left_kernel_of_one_minus_eps hC₁ h_finrank_pos_6 D.l_prime nonvanishing_product_condition_index_type.l_prime hD.1 h_coeff_eq_9 h2'
  obtain ⟨c₂, hc₂, hk₂⟩ := coefficient_height_bound_gaussian_theta_transformations left_kernel_of_one_minus_eps hC₁ h_finrank_pos_6 nonvanishing_product_condition_index_type.l_prime D.l_prime h_last_hyp_3.1 h2' h_coeff_eq_9
  obtain ⟨c₃, hc₃, hk₃⟩ := coefficient_height_bound_gaussian_theta_transformations left_kernel_of_one_minus_eps hC₁ tower_degree_lower_bound D.sc_nnreal (nonvanishing_product_condition_index_type.s / D.s) hD.2.1 h_g3_fixed h_a4_ne_zero
  obtain ⟨n, M, hn, hcM, h_valuation_nonneg, neg_vec_bound_3⟩ :=
    clear_rational_denominators (Sum.elim c₁ (Sum.elim c₂ c₃)) B
      (by rintro (k | k | k); exacts [hk₁ k, hk₂ k, hk₃ k])
  have hcard :
      (Fintype.card (Fin (finrank ℚ L') ⊕ Fin (finrank ℚ L') ⊕ Fin (finrank ℚ L)) : ℝ) + 1 ≤
        3 * N + 1 := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    push_cast
    have a1 : (finrank ℚ L' : ℝ) ≤ N := by exact_mod_cast h_finrank_pos_6
    have a2 : (finrank ℚ L : ℝ) ≤ N := by exact_mod_cast tower_degree_lower_bound
    linarith
  refine ⟨coeff_selector n M, ⟨hn, ?_, ?_, ?_⟩, ?_⟩
  · exact integral_representation_gaussian_theta_transformations hc₁ fun k => hcM (Sum.inl k)
  · exact integral_representation_gaussian_theta_transformations hc₂ fun k => hcM (Sum.inr (Sum.inl k))
  · exact integral_representation_gaussian_theta_transformations hc₃ fun k => hcM (Sum.inr (Sum.inr k))
  · have hfin : (3 * N + 1 : ℝ) * B =
        (((3 * N + 1) * (F₁ N * (2 * N * N + 1)) : ℕ) : ℝ) * (normalized_log_height_gaussian_theta_transformations_2 t + 1) := by
      rw [filter_set, max_eq_left (Nat.cast_nonneg _), max_eq_left (Nat.cast_nonneg _)]
      push_cast
      ring
    rintro (u | i)
    · calc bounded_height_framework.negation_vector n ≤ _ := h_valuation_nonneg
        _ ≤ (3 * N + 1) * B := mul_le_mul_of_nonneg_right (by linarith) hB
        _ = _ := hfin
    · calc bounded_height_framework.negation_vector (M i) ≤ _ := neg_vec_bound_3 i
        _ ≤ (3 * N + 1) * B := mul_le_mul_of_nonneg_right hcard hB
        _ = _ := hfin

end bounded_height_framework.gaussian_theta_transformations
