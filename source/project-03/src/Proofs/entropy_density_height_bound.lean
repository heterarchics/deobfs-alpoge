module
public import Proofs.uniform_approximation_chain
public import Proofs.restricted_height_spectrum
public import Proofs.finite_place_height_bound_2

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.growth_bound_monotonicity
open Finset Real NumberField IsDedekindDomain Module bounded_height_framework.V.algebraic_independence_bounding valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.restricted_height_spectrum_bounds
open scoped Classical

private theorem weighted_sum_inequality_entropy_density_shifted_bounds {K : Type} [Field K] [NumberField K]
    (cls : Finset (Finset K)) (wt : Finset K → ℝ) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (Δ : HeightOneSpectrum (𝓞 K) → ℕ) (m : HeightOneSpectrum (𝓞 K) → Finset K → ℤ) (K₁ : ℝ) (R₀ : ℕ)
    (kernel_nonzero : ∀ Γ ∈ cls, Γ.Nonempty ∧ (0 : K) ∉ Γ) (wt_nonneg : ∀ Γ, 0 ≤ wt Γ) (h_weight_bound_12 : ∑ Γ ∈ cls, wt Γ = 1)
    (aeval_gen_zero : ∀ Γ ∈ cls, ∀ c ∈ Γ, ∀ c' ∈ Γ, (∀ q ∉ S, valuation_log_val q c = valuation_log_val q c') ∧ ∀ w : InfinitePlace K, w c < 2 * w c')
    (hm : ∀ q ∈ S, ∑ Γ ∈ cls, wt Γ * (∑ c ∈ Γ, |(valuation_log_val q c : ℝ) - m q Γ|) / #Γ ≤ K₁ * Δ q) :
    ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (∑ c₀ ∈ Γ, ∑ c ∈ Γ, degree_weight_finsupp (c / c₀)) / (#Γ : ℝ) ^ 2 ≤
      Real.log 2 + 2 * K₁ * ((∑ q ∈ S, (Δ q : ℝ) * local_height_weight q) / finrank ℚ K) := by
  set d : ℝ := (finrank ℚ K : ℝ) with d_finrank
  have hd : 0 < d := Nat.cast_pos.2 Module.finrank_pos
  have nonvanishing_log_representation : ∀ q : HeightOneSpectrum (𝓞 K), 0 ≤ local_height_weight q := fun q => Real.log_natCast_nonneg _
  set g : Finset K → K → ℝ := fun Γ c => ∑ q ∈ S, local_height_weight q * |(valuation_log_val q c : ℝ) - m q Γ| with def_g_def
  have linear_dep_witness : ∀ Γ : Finset K, (∑ c ∈ Γ, g Γ c) / #Γ =
      ∑ q ∈ S, local_height_weight q * ((∑ c ∈ Γ, |(valuation_log_val q c : ℝ) - m q Γ|) / #Γ) := by
    intro Γ
    rw [def_g_def]
    simp only
    rw [sum_comm, sum_div]
    refine sum_congr rfl fun q _ => ?_
    rw [← mul_sum, mul_div_assoc]
  have intermediate_claim : ∀ Γ ∈ cls, (∑ c₀ ∈ Γ, ∑ c ∈ Γ, degree_weight_finsupp (c / c₀)) / (#Γ : ℝ) ^ 2 ≤
      Real.log 2 + 2 * (∑ q ∈ S, local_height_weight q * ((∑ c ∈ Γ, |(valuation_log_val q c : ℝ) - m q Γ|) / #Γ)) / d := by
    intro Γ hΓ
    obtain ⟨kernel_elem, h0⟩ := kernel_nonzero Γ hΓ
    have hn : (0 : ℝ) < #Γ := by exact_mod_cast kernel_elem.card_pos
    have h_lift_preserves_pair : ∀ c₀ ∈ Γ, ∀ c ∈ Γ, degree_weight_finsupp (c / c₀) ≤ Real.log 2 + (g Γ c + g Γ c₀) / d := by
      intro c₀ hc₀ c hc
      have h := log_height_root_ratio_bound_entropy_axioms_and_sumset_bounds K S c₀ c (fun h => h0 (h ▸ hc₀)) (fun h => h0 (h ▸ hc)) (aeval_gen_zero Γ hΓ c₀ hc₀ c hc).1
        (aeval_gen_zero Γ hΓ c hc c₀ hc₀).2
      rw [← d_finrank] at h
      refine h.trans (add_le_add le_rfl (div_le_div_of_nonneg_right ?_ hd.le))
      rw [def_g_def]
      simp only
      rw [← sum_add_distrib]
      refine sum_le_sum fun q _ => ?_
      have := abs_sub_le (valuation_log_val q c : ℝ) (m q Γ) (valuation_log_val q c₀)
      rw [abs_sub_comm (m q Γ : ℝ)] at this
      nlinarith [nonvanishing_log_representation q]
    have hsum : ∑ c₀ ∈ Γ, ∑ c ∈ Γ, degree_weight_finsupp (c / c₀) ≤
        ∑ c₀ ∈ Γ, ∑ c ∈ Γ, (Real.log 2 + (g Γ c + g Γ c₀) / d) :=
      sum_le_sum fun c₀ hc₀ => sum_le_sum fun c hc => h_lift_preserves_pair c₀ hc₀ c hc
    have hcomp : ∑ c₀ ∈ Γ, ∑ c ∈ Γ, (Real.log 2 + (g Γ c + g Γ c₀) / d) =
        (#Γ : ℝ) ^ 2 * Real.log 2 + 2 * #Γ * (∑ c ∈ Γ, g Γ c) / d := by
      simp only [sum_add_distrib, sum_const, nsmul_eq_mul, div_eq_mul_inv, ← sum_mul, ← mul_sum]
      ring
    rw [← linear_dep_witness, div_le_iff₀ (by positivity)]
    have : (Real.log 2 + 2 * ((∑ c ∈ Γ, g Γ c) / #Γ) / d) * (#Γ : ℝ) ^ 2 =
        (#Γ : ℝ) ^ 2 * Real.log 2 + 2 * #Γ * (∑ c ∈ Γ, g Γ c) / d := by
      field_simp
    linarith
  calc ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (∑ c₀ ∈ Γ, ∑ c ∈ Γ, degree_weight_finsupp (c / c₀)) / (#Γ : ℝ) ^ 2
      ≤ ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (Real.log 2 +
          2 * (∑ q ∈ S, local_height_weight q * ((∑ c ∈ Γ, |(valuation_log_val q c : ℝ) - m q Γ|) / #Γ)) / d) := by
        refine sum_le_sum fun Γ hΓ => ?_
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (intermediate_claim Γ (mem_filter.1 hΓ).1) (wt_nonneg Γ)
    _ ≤ ∑ Γ ∈ cls, wt Γ * (Real.log 2 +
          2 * (∑ q ∈ S, local_height_weight q * ((∑ c ∈ Γ, |(valuation_log_val q c : ℝ) - m q Γ|) / #Γ)) / d) := by
        refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun Γ _ _ => mul_nonneg (wt_nonneg Γ) ?_
        have : 0 ≤ ∑ q ∈ S, local_height_weight q * ((∑ c ∈ Γ, |(valuation_log_val q c : ℝ) - m q Γ|) / #Γ) :=
          sum_nonneg fun q _ => mul_nonneg (nonvanishing_log_representation q) (div_nonneg (sum_nonneg fun c _ => abs_nonneg _)
            (Nat.cast_nonneg _))
        have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        positivity
    _ = Real.log 2 + 2 * (∑ q ∈ S, local_height_weight q * ∑ Γ ∈ cls, wt Γ * (∑ c ∈ Γ, |(valuation_log_val q c : ℝ) - m q Γ|) / #Γ) / d := by
        simp only [mul_add, sum_add_distrib, ← sum_mul, h_weight_bound_12, one_mul]
        congr 1
        have e : ∀ Γ ∈ cls, wt Γ * (2 * (∑ q ∈ S, local_height_weight q * ((∑ c ∈ Γ, |(valuation_log_val q c : ℝ) - m q Γ|) / #Γ)) / d) =
            2 * (∑ q ∈ S, local_height_weight q * (wt Γ * (∑ c ∈ Γ, |(valuation_log_val q c : ℝ) - m q Γ|) / #Γ)) / d := by
          intro Γ _
          rw [show ∑ q ∈ S, local_height_weight q * (wt Γ * (∑ c ∈ Γ, |(valuation_log_val q c : ℝ) - m q Γ|) / #Γ) =
              wt Γ * ∑ q ∈ S, local_height_weight q * ((∑ c ∈ Γ, |(valuation_log_val q c : ℝ) - m q Γ|) / #Γ) from by
            rw [mul_sum]; exact sum_congr rfl fun q _ => by ring]
          ring
        rw [sum_congr rfl e, ← sum_div, ← mul_sum, sum_comm]
        simp_rw [← mul_sum]
    _ ≤ Real.log 2 + 2 * (∑ q ∈ S, local_height_weight q * (K₁ * Δ q)) / d := by
        gcongr with q hq
        · exact nonvanishing_log_representation q
        · exact hm q hq
    _ = Real.log 2 + 2 * K₁ * ((∑ q ∈ S, (Δ q : ℝ) * local_height_weight q) / finrank ℚ K) := by
        simp only [mul_sum, sum_div]
        congr 1
        exact sum_congr rfl fun q _ => by ring

private theorem pigeonhole_height_bound_entropy_density_shifted_bounds {K : Type} [Field K] [NumberField K] (Γ : Finset K) (H : ℝ) (M : ℕ)
    (hH : 0 ≤ H) (h0 : (0 : K) ∉ Γ) (kernel_nonzero : Γ.Nonempty)
    (hM : ∀ U : Finset K, (∀ x ∈ U, degree_weight_finsupp x ≤ H) → #U ≤ M) (hΓ : 2 * M ≤ #Γ) :
    H / 2 ≤ (∑ c₀ ∈ Γ, ∑ c ∈ Γ, degree_weight_finsupp (c / c₀)) / (#Γ : ℝ) ^ 2 := by
  have hg : ∀ x : K, 0 ≤ degree_weight_finsupp x := fun x => div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)
  have gamma_pos_2 : (0 : ℝ) < #Γ := by exact_mod_cast kernel_nonzero.card_pos
  have key : ∀ c₀ ∈ Γ, (#Γ : ℝ) * H / 2 ≤ ∑ c ∈ Γ, degree_weight_finsupp (c / c₀) := by
    intro c₀ hc₀
    have c_nonneg_x : c₀ ≠ 0 := fun h => h0 (h ▸ hc₀)
    have h_j_bound_2 : #(Γ.filter fun c => degree_weight_finsupp (c / c₀) ≤ H) ≤ M := by
      have hinj : Set.InjOn (fun c => c / c₀) (Γ.filter fun c => degree_weight_finsupp (c / c₀) ≤ H : Set K) := by
        intro x _ y _ hxy
        simpa [div_left_inj' c_nonneg_x] using hxy
      rw [← card_image_of_injOn hinj]
      apply hM
      intro x hx
      obtain ⟨c, hc, rfl⟩ := mem_image.1 hx
      exact (mem_filter.1 hc).2
    have hsplit := card_filter_add_card_filter_not (s := Γ) (fun c => degree_weight_finsupp (c / c₀) ≤ H)
    have h_vanishing_graded : ((#Γ : ℝ) - M) * H ≤ ∑ c ∈ Γ with ¬ degree_weight_finsupp (c / c₀) ≤ H, degree_weight_finsupp (c / c₀) := by
      have h1 : ∑ c ∈ Γ with ¬ degree_weight_finsupp (c / c₀) ≤ H, H ≤ ∑ c ∈ Γ with ¬ degree_weight_finsupp (c / c₀) ≤ H, degree_weight_finsupp (c / c₀) :=
        sum_le_sum fun c hc => le_of_lt (not_le.1 (mem_filter.1 hc).2)
      rw [sum_const, nsmul_eq_mul] at h1
      have h2 : (#Γ : ℝ) - M ≤ #(Γ.filter fun c => ¬ degree_weight_finsupp (c / c₀) ≤ H) := by
        have e1 : (#Γ : ℝ) = #(Γ.filter fun c => degree_weight_finsupp (c / c₀) ≤ H) + #(Γ.filter fun c => ¬ degree_weight_finsupp (c / c₀) ≤ H) := by
          exact_mod_cast hsplit.symm
        have e2 : (#(Γ.filter fun c => degree_weight_finsupp (c / c₀) ≤ H) : ℝ) ≤ M := by exact_mod_cast h_j_bound_2
        linarith
      nlinarith
    have h_prod_bound_2 : ∑ c ∈ Γ with ¬ degree_weight_finsupp (c / c₀) ≤ H, degree_weight_finsupp (c / c₀) ≤ ∑ c ∈ Γ, degree_weight_finsupp (c / c₀) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun c _ _ => hg _
    have hM2 : (2 * M : ℝ) ≤ #Γ := by exact_mod_cast hΓ
    nlinarith
  have cubic_diophantine_bound_for_helper_fn : (#Γ : ℝ) * (#Γ * H / 2) ≤ ∑ c₀ ∈ Γ, ∑ c ∈ Γ, degree_weight_finsupp (c / c₀) := by
    have := sum_le_sum key
    rwa [sum_const, nsmul_eq_mul] at this
  rw [le_div_iff₀ (by positivity)]
  nlinarith

private theorem main_nonexistence_result_entropy_density_shifted_bounds (r : ℕ) (κ K₁ A ε a_bound : ℝ) (k E M D R₀ : ℕ) (hκ : 0 < κ) (hK₁ : 0 < K₁)
    (hA : 0 ≤ A) (h_epsilon_def : ε = κ ^ 2 / (384 * K₁)) (h_product_eq : 0 ≤ a_bound)
    (hk : 8 * (r + 16 * A * K₁ / κ + 1) / κ ≤ k)
    (hSU : ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ r → ∀ k' ≤ k,
      ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (s : K) (u : Fin k' → K) (T : ℝ), 0 ≤ T → s ≠ 0 →
      (∀ j, u j ≠ 0 ∧ u j ≠ 1) → (∀ q ∉ S, valuation_log_val q s = 0 ∧ ∀ j, valuation_log_val q (u j) = 0) → degree_weight_finsupp s ≤ T →
      (∀ j, degree_weight_finsupp (u j) ≤ T) → ¬ has_small_degree_annihilator E (fun o : Option (Fin k') => o.elim s u) →
        (∑ q ∈ S, ∑ j, (max 0 (valuation_log_val q (u j - 1)) : ℝ) * local_height_weight q) / finrank ℚ K ≤
          ∑ q ∈ S, local_height_weight q + A * T + ε * ∑ j, degree_weight_finsupp (u j) + a_bound)
    (hM : ∀ (K : Type) [Field K] [NumberField K] (U : Finset K), finrank ℚ K ≤ r →
      (∀ x ∈ U, degree_weight_finsupp x ≤ 8 * (Real.log 2 + 2 * K₁ * (8 * (A + ε * k) * Real.log 2 / κ + a_bound)) + 1) → #U ≤ M)
    (hD : ∀ (K : Type) [Field K] [CharZero K] (U : Fin (k + 1) → Finset K) (R : ℕ), 1 ≤ R → (∀ j, R ≤ #(U j)) →
      (#((Fintype.piFinset U).filter fun u => has_small_degree_annihilator E u) : ℝ) * R ≤ D * #(Fintype.piFinset U))
    (h_r0_lower_bound : 1 ≤ R₀) (h_bound_2m : 2 * M ≤ R₀) (h_radius_bound_4 : 4 * ((D : ℝ) + k) / κ ≤ R₀)
    (K : Type) [Field K] [NumberField K] (total_coeff_degree : finrank ℚ K ≤ r) : ¬ lattice_reduction_core K κ K₁ R₀ := by
  have hε : 0 < ε := by rw [h_epsilon_def]; positivity
  have h_log_two_nonneg : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set ρ₁ : ℝ := 8 * (A + ε * k) * Real.log 2 / κ + a_bound with h_rho_def
  have h_psi_prop_4 : 0 ≤ ρ₁ := by positivity
  set H₀ : ℝ := Real.log 2 + 2 * K₁ * ρ₁ with h_h_zero_def
  have h_mem_ideal : 0 ≤ H₀ := by positivity
  clear_value ρ₁ H₀
  rintro ⟨cls, wt, S, Δ, m, kernel_nonzero, wt_nonneg, h_weight_bound_12, aeval_gen_zero, h_det_norm_lower_bound, hS⟩
  have hd : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.2 Module.finrank_pos
  have hdr : (finrank ℚ K : ℝ) ≤ r := by exact_mod_cast total_coeff_degree
  have log_bound_2 : ∀ q : HeightOneSpectrum (𝓞 K), 0 ≤ local_height_weight q := fun q => Real.log_natCast_nonneg _
  set ρ : ℝ := (∑ q ∈ S, (Δ q : ℝ) * local_height_weight q) / finrank ℚ K with rho_def
  have h_delta_bound_4 : 0 ≤ ρ := div_nonneg (sum_nonneg fun q _ => mul_nonneg (Nat.cast_nonneg _) (log_bound_2 q)) hd.le
  set H₁ : ℝ := Real.log 2 + 2 * K₁ * ρ with h_height_def
  have hH₁ : 0 < H₁ := by positivity
  set T : ℝ := 8 * H₁ / κ with newton_map
  have hT : 0 < T := by positivity
  clear_value ρ H₁ T
  set B : ℝ := r * ρ + A * T + ε * k * T + a_bound with filter_set
  have hB : 0 ≤ B := by positivity
  clear_value B
  have sum_log_norm_bound : ∑ q ∈ S, local_height_weight q ≤ r * ρ := by
    have h1 : ∑ q ∈ S, local_height_weight q ≤ ∑ q ∈ S, (Δ q : ℝ) * local_height_weight q :=
      sum_le_sum fun q hq => le_mul_of_one_le_left (log_bound_2 q) (by exact_mod_cast (hS q hq).1)
    have h2 : ∑ q ∈ S, (Δ q : ℝ) * local_height_weight q = finrank ℚ K * ρ := by
      rw [rho_def]; field_simp
    nlinarith
  have h_tau_4 : ∀ k' ≤ k, ∀ (s : K) (u : Fin k' → K), s ≠ 0 → (∀ j, u j ≠ 0 ∧ u j ≠ 1) →
      (∀ q ∉ S, valuation_log_val q s = 0 ∧ ∀ j, valuation_log_val q (u j) = 0) → degree_weight_finsupp s ≤ T → (∀ j, degree_weight_finsupp (u j) ≤ T) →
      ¬ has_small_degree_annihilator E (fun o : Option (Fin k') => o.elim s u) →
        (∑ q ∈ S, ∑ j, (max 0 (valuation_log_val q (u j - 1)) : ℝ) * local_height_weight q) / finrank ℚ K ≤ B := by
    intro k' hk' s u hs hu cover_by_balls h_mul_le_13 hu_basis h_extra_36
    have h := hSU K total_coeff_degree k' hk' S s u T hT.le hs hu cover_by_balls h_mul_le_13 hu_basis h_extra_36
    have hsum : ∑ j, degree_weight_finsupp (u j) ≤ k * T := by
      have h3 := sum_le_card_nsmul univ (fun j => degree_weight_finsupp (u j)) T fun j _ => hu_basis j
      simp only [card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
      have h4 : (k' : ℝ) * T ≤ k * T := mul_le_mul_of_nonneg_right (by exact_mod_cast hk') hT.le
      linarith
    have w_nhds_subset : ε * ∑ j, degree_weight_finsupp (u j) ≤ ε * k * T := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsum hε.le
    linarith
  set B' : ℝ := B + k * ρ / 3 * ((D + k) / R₀) with h_b_prime_def_2
  set β : ℝ := 2 * k * ρ / (3 * T) with beta_def
  have hB' : 0 ≤ B' := by positivity
  have hβ : 0 ≤ β := by positivity
  clear_value B' β
  have intermediate_claim : ∀ Γ ∈ cls.filter fun Γ => R₀ ≤ #Γ,
      (k : ℝ) * ((∑ c₀ ∈ Γ, ∑ c ∈ Γ, restricted_height_sum_restricted_height_spectrum_bounds S Δ (c / c₀)) / (#Γ : ℝ) ^ 2) ≤
        B' + β * ((∑ c₀ ∈ Γ, ∑ c ∈ Γ, degree_weight_finsupp (c / c₀)) / (#Γ : ℝ) ^ 2) := by
    intro Γ hΓ
    obtain ⟨h_continuous_map, gamma_eq_2⟩ := mem_filter.1 hΓ
    obtain ⟨kernel_elem, h0⟩ := kernel_nonzero Γ h_continuous_map
    have hn : (0 : ℝ) < #Γ := by exact_mod_cast kernel_elem.card_pos
    have hc : ∀ c₀ ∈ Γ, (k : ℝ) * ((∑ c ∈ Γ, restricted_height_sum_restricted_height_spectrum_bounds S Δ (c / c₀)) / #Γ) ≤
        B' + β * ((∑ c ∈ Γ, degree_weight_finsupp (c / c₀)) / #Γ) := fun c₀ hc₀ => by
      rw [h_b_prime_def_2, beta_def]
      exact average_height_ratio_bound S Δ Γ c₀ k E D R₀ ρ T B h0 hc₀
        (fun c hc q hq => (aeval_gen_zero Γ h_continuous_map c hc c₀ hc₀).1 q hq) gamma_eq_2 h_r0_lower_bound rho_def hT hB
        (fun U R hR hU => hD K U R hR hU) h_tau_4
    have e1 : (k : ℝ) * ((∑ c₀ ∈ Γ, ∑ c ∈ Γ, restricted_height_sum_restricted_height_spectrum_bounds S Δ (c / c₀)) / (#Γ : ℝ) ^ 2) =
        (∑ c₀ ∈ Γ, (k : ℝ) * ((∑ c ∈ Γ, restricted_height_sum_restricted_height_spectrum_bounds S Δ (c / c₀)) / #Γ)) / #Γ := by
      rw [← mul_sum, ← sum_div]; field_simp
    have e2 : B' + β * ((∑ c₀ ∈ Γ, ∑ c ∈ Γ, degree_weight_finsupp (c / c₀)) / (#Γ : ℝ) ^ 2) =
        (∑ c₀ ∈ Γ, (B' + β * ((∑ c ∈ Γ, degree_weight_finsupp (c / c₀)) / #Γ))) / #Γ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← sum_div]; field_simp
    rw [e1, e2]
    exact div_le_div_of_nonneg_right (sum_le_sum hc) hn.le
  have h_weight_lower_bnd := spectrum_weight_lower_bound cls wt S Δ κ R₀ kernel_nonzero fun q hq => (hS q hq).2.2
  have h_weighted_sum_bound_2 := weighted_sum_inequality_entropy_density_shifted_bounds cls wt S Δ m K₁ R₀ kernel_nonzero wt_nonneg h_weight_bound_12 aeval_gen_zero fun q hq => (hS q hq).2.1
  rw [← rho_def] at h_weight_lower_bnd h_weighted_sum_bound_2
  rw [← h_height_def] at h_weighted_sum_bound_2
  have det_bound : ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ ≤ 1 :=
    h_weight_bound_12 ▸ sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun Γ _ _ => wt_nonneg Γ
  have derivation_comb_zero : (k : ℝ) * (κ * ρ / 3) ≤ B' + β * H₁ := by
    calc (k : ℝ) * (κ * ρ / 3)
        ≤ k * ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (∑ c₀ ∈ Γ, ∑ c ∈ Γ, restricted_height_sum_restricted_height_spectrum_bounds S Δ (c / c₀)) / (#Γ : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left h_weight_lower_bnd (Nat.cast_nonneg _)
      _ = ∑ Γ ∈ cls with R₀ ≤ #Γ,
            wt Γ * ((k : ℝ) * ((∑ c₀ ∈ Γ, ∑ c ∈ Γ, restricted_height_sum_restricted_height_spectrum_bounds S Δ (c / c₀)) / (#Γ : ℝ) ^ 2)) := by
          rw [mul_sum]; exact sum_congr rfl fun Γ _ => by ring
      _ ≤ ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (B' + β * ((∑ c₀ ∈ Γ, ∑ c ∈ Γ, degree_weight_finsupp (c / c₀)) / (#Γ : ℝ) ^ 2)) :=
          sum_le_sum fun Γ hΓ => mul_le_mul_of_nonneg_left (intermediate_claim Γ hΓ) (wt_nonneg Γ)
      _ = B' * ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ +
            β * ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (∑ c₀ ∈ Γ, ∑ c ∈ Γ, degree_weight_finsupp (c / c₀)) / (#Γ : ℝ) ^ 2 := by
          rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun Γ _ => by ring
      _ ≤ B' * 1 + β * H₁ :=
          add_le_add (mul_le_mul_of_nonneg_left det_bound hB') (mul_le_mul_of_nonneg_left h_weighted_sum_bound_2 hβ)
      _ = B' + β * H₁ := by ring
  have h_beta_bounded : β * H₁ = k * κ * ρ / 12 := by
    rw [beta_def, newton_map]; field_simp; ring
  have mul_ineq : k * ρ / 3 * (((D : ℝ) + k) / R₀) ≤ k * κ * ρ / 12 := by
    have hR : (0 : ℝ) < R₀ := by exact_mod_cast h_r0_lower_bound
    have h1 : ((D : ℝ) + k) / R₀ ≤ κ / 4 := by
      rw [div_le_iff₀ hR]
      rw [div_le_iff₀ hκ] at h_radius_bound_4
      linarith
    calc k * ρ / 3 * (((D : ℝ) + k) / R₀) ≤ k * ρ / 3 * (κ / 4) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = k * κ * ρ / 12 := by ring
  have h_extra_32 : ε * k * T = 8 * ε * k * Real.log 2 / κ + k * κ * ρ / 24 := by
    rw [h_epsilon_def, newton_map, h_height_def]; field_simp; ring
  have h_transpose_eq : A * T = 8 * A * Real.log 2 / κ + 16 * A * K₁ / κ * ρ := by
    rw [newton_map, h_height_def]; field_simp; ring
  have hk' : (r : ℝ) + 16 * A * K₁ / κ + 1 ≤ k * κ / 8 := by
    rw [div_le_iff₀ hκ] at hk
    linarith
  have ball_subset_2 : ρ ≤ ρ₁ := by
    have h1 : (k : ℝ) * κ * ρ / 6 ≤ B := by
      have := derivation_comb_zero
      rw [h_b_prime_def_2, h_beta_bounded] at this
      linarith [mul_ineq]
    rw [filter_set, h_extra_32, h_transpose_eq] at h1
    have h2 := mul_le_mul_of_nonneg_right hk' h_delta_bound_4
    rw [h_rho_def]
    have h3 : 8 * ε * k * Real.log 2 / κ + 8 * A * Real.log 2 / κ = 8 * (A + ε * k) * Real.log 2 / κ := by ring
    linarith
  have bound_monotone_exponent : ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (∑ c₀ ∈ Γ, ∑ c ∈ Γ, degree_weight_finsupp (c / c₀)) / (#Γ : ℝ) ^ 2 ≤ H₀ := by
    refine h_weighted_sum_bound_2.trans ?_
    rw [h_h_zero_def]
    have := mul_le_mul_of_nonneg_left ball_subset_2 (by positivity : (0 : ℝ) ≤ 2 * K₁)
    linarith
  have ideal_restriction_norm_bound : (8 * H₀ + 1) / 2 * ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ ≤
      ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (∑ c₀ ∈ Γ, ∑ c ∈ Γ, degree_weight_finsupp (c / c₀)) / (#Γ : ℝ) ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun Γ hΓ => ?_
    obtain ⟨h_continuous_map, gamma_eq_2⟩ := mem_filter.1 hΓ
    obtain ⟨kernel_elem, h0⟩ := kernel_nonzero Γ h_continuous_map
    have h := pigeonhole_height_bound_entropy_density_shifted_bounds Γ (8 * H₀ + 1) M (by positivity) h0 kernel_elem
      (fun U hU => hM K U total_coeff_degree hU) (h_bound_2m.trans gamma_eq_2)
    rw [mul_div_assoc]
    calc (8 * H₀ + 1) / 2 * wt Γ = wt Γ * ((8 * H₀ + 1) / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (wt_nonneg Γ)
  have z_sub_x_ne_zero : (8 * H₀ + 1) / 2 * (1 / 4) ≤ (8 * H₀ + 1) / 2 * ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ :=
    mul_le_mul_of_nonneg_left h_det_norm_lower_bound (by positivity)
  linarith

theorem height_and_filter_implies_nonexistence_entropy_density_shifted_bounds_2 : height_and_filter_implies_nonexistence_entropy_density_shifted_bounds_3 := by
  intro hN h_vanishing_criterion G hU u g hu hg h_g_dominates K _ _ total_coeff_degree
  obtain ⟨E, hE⟩ : ∃ E, E = G g := ⟨_, rfl⟩
  rw [← hE] at h_g_dominates ⊢
  obtain ⟨k, hk⟩ : ∃ k, k = 656 * u ^ 5 := ⟨_, rfl⟩
  obtain ⟨R₀, hR₀⟩ : ∃ R₀, R₀ = 2 ^ (E + 2) ^ g := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = (E + 2) ^ (k + 3) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = 2 ^ P := ⟨_, rfl⟩
  rw [← hR₀]
  have h_u_le_pow5 : u ≤ u ^ 5 := Nat.le_self_pow (by norm_num) u
  have h_pow_le_6 : u ^ 3 ≤ u ^ 5 := Nat.pow_le_pow_right hu (by norm_num)
  have h_one_le_pow_10 : 1 ≤ u ^ 5 := Nat.one_le_pow _ _ hu
  have h_k_le_g : k + 4 ≤ g := by omega
  have h_e_lower_bound : 2000 ≤ E := by omega
  have h_integral : 2 * 2 ^ (10 * (u + 1) ^ 3 * (E ^ 2 + 1)) ≤ R₀ := by
    rw [hR₀, ← pow_succ']
    refine Nat.pow_le_pow_right (by norm_num) ?_
    have h1 : (u + 1) ^ 3 ≤ E := by
      have : (u + 1) ^ 3 ≤ (2 * u) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have z_sub_x_ne_zero : (2 * u) ^ 3 = 8 * u ^ 3 := by ring
      omega
    have h2 : 10 * E * (E ^ 2 + 1) + 1 ≤ (E + 2) ^ 4 := by nlinarith [Nat.mul_le_mul_right (E ^ 3) h_e_lower_bound]
    have h3 : (E + 2) ^ 4 ≤ (E + 2) ^ g := Nat.pow_le_pow_right (by omega) (by omega)
    have h4 : 10 * (u + 1) ^ 3 * (E ^ 2 + 1) ≤ 10 * E * (E ^ 2 + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 10 h1)
    omega
  have coproduct_pair_prop : 4 * (D + k) * u ≤ R₀ := by
    have h_conjugation : E + 2 ≤ P := hP ▸ Nat.le_self_pow (by omega) _
    have h_product_bound_7 : P < D := hD ▸ Nat.lt_two_pow_self
    have two_p_ne_zero : 2 * P ≤ (E + 2) ^ g := by
      calc 2 * P ≤ (E + 2) * P := Nat.mul_le_mul_right _ (by omega)
        _ = (E + 2) ^ (k + 4) := by rw [hP]; ring
        _ ≤ (E + 2) ^ g := Nat.pow_le_pow_right (by omega) h_k_le_g
    have h_d_mul_d_inv : D * D ≤ R₀ := by
      rw [hD, hR₀, ← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have h_degree_eq_5 : k ≤ D := by omega
    have h_eight_u_le_d : 8 * u ≤ D := by omega
    nlinarith [Nat.mul_le_mul_right u h_degree_eq_5, Nat.mul_le_mul_left D h_eight_u_le_d]
  have hx : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have hx0 : (0 : ℝ) < u := by linarith
  have hx2 : (u : ℝ) ^ 2 ≤ (u : ℝ) ^ 5 := pow_le_pow_right₀ hx (by norm_num)
  have hx3 : (u : ℝ) ^ 3 ≤ (u : ℝ) ^ 5 := pow_le_pow_right₀ hx (by norm_num)
  have hx1 : (u : ℝ) ≤ (u : ℝ) ^ 5 := by simpa using pow_le_pow_right₀ hx (by norm_num : 1 ≤ 5)
  have h_k_le_d : (k : ℝ) = 656 * (u : ℝ) ^ 5 := by rw [hk]; push_cast; ring
  have h_g_le_n_3 : (g : ℝ) = 2000 * (u : ℝ) ^ 5 := by rw [hg]; push_cast; ring
  have h_taylor_eq : 2000 * (u : ℝ) ^ 5 ≤ E := by rw [← h_g_le_n_3]; exact_mod_cast h_g_dominates
  have log_height_division_bound : ∀ a : ℝ, a / (1 / (u : ℝ)) = a * u := fun a => by rw [div_div_eq_mul_div, div_one]
  have complexification_tensor_lift : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have l_pos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine main_nonexistence_result_entropy_density_shifted_bounds u (1 / u) u (4 * (u : ℝ) ^ 2 + 1) (1 / (384 * (u : ℝ) ^ 3)) (2 * (u : ℝ) ^ 2 + 2 * k + E)
    k E (2 ^ (10 * (u + 1) ^ 3 * (E ^ 2 + 1))) D R₀ (by positivity) hx0 (by positivity)
    (by field_simp) (by positivity) ?_ ?_ ?_ ?_ (hR₀ ▸ Nat.one_le_two_pow) h_integral ?_ K total_coeff_degree
  · rw [log_height_division_bound, log_height_division_bound, h_k_le_d]
    nlinarith
  · intro K' _ _ h_deriv_degree_le k' hk' S s v T hT hs boolean_component_weight h_span_eq_germ_submodule h_mul_le_13 h_intro_68 h_extra_36
    have h3 : 3 ≤ 1 / (384 * (u : ℝ) ^ 3) * g := by
      rw [h_g_le_n_3, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
      nlinarith
    have h := hU u k' g _ (by omega) (by omega) h3 K' h_deriv_degree_le S s v T hT hs boolean_component_weight h_span_eq_germ_submodule h_mul_le_13 h_intro_68 (hE ▸ h_extra_36)
    have h_k_prime_eq : (k' : ℝ) ≤ k := by exact_mod_cast hk'
    rw [← hE] at h
    linarith
  · intro K' _ _ U h_deriv_degree_le b_in_k0
    refine hN u (E ^ 2) K' U h_deriv_degree_le fun y hy => (b_in_k0 y hy).trans ?_
    have h_eps_bound : 1 / (384 * (u : ℝ) ^ 3) * k = 41 / 24 * (u : ℝ) ^ 2 := by rw [h_k_le_d]; field_simp; ring
    rw [h_eps_bound, log_height_division_bound, h_k_le_d]
    have hA : 0 ≤ 8 * (4 * (u : ℝ) ^ 2 + 1 + 41 / 24 * (u : ℝ) ^ 2) * (u : ℝ) := by positivity
    have h_witness_54 := mul_le_mul_of_nonneg_left complexification_tensor_lift hA
    have hρ : 8 * (4 * (u : ℝ) ^ 2 + 1 + 41 / 24 * (u : ℝ) ^ 2) * Real.log 2 * u +
        (2 * (u : ℝ) ^ 2 + 2 * (656 * (u : ℝ) ^ 5) + E) ≤ 2 * E := by nlinarith
    have h_e_eq_zero : (2000 : ℝ) ≤ E := by nlinarith
    push_cast
    nlinarith
  · intro K' _ _ U R hR h_subset_closure
    have h := h_vanishing_criterion E (k + 1) K' U R hR h_subset_closure
    rwa [show k + 1 + 2 = k + 3 by ring, ← hP, ← hD] at h
  · rw [log_height_division_bound]
    exact_mod_cast coproduct_pair_prop

end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.growth_bound_monotonicity
