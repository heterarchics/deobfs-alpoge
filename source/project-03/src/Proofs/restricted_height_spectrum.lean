module
public import Proofs.product_entropy_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.restricted_height_spectrum_bounds
open Finset Real NumberField IsDedekindDomain Module bounded_height_framework.V.algebraic_independence_bounding valuation_height_bounds_3.entropy_axioms_and_sumset_bounds
open scoped Classical

noncomputable def restricted_height_sum_restricted_height_spectrum_bounds {K : Type} [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))
    (Δ : HeightOneSpectrum (𝓞 K) → ℕ) (x : K) : ℝ :=
  ∑ q ∈ S with (x = 1 ∨ (Δ q : ℤ) ≤ 3 * valuation_log_val q (x - 1)), (Δ q : ℝ) / 3 * local_height_weight q / finrank ℚ K

theorem injective_index_extension {σ τ F : Type} [CommRing F] {ι : σ → τ} (hι : Function.Injective ι)
    {v : τ → F} {e E : ℕ} (he : e ≤ E) (h : has_small_degree_annihilator e (v ∘ ι)) : has_small_degree_annihilator E v := by
  obtain ⟨H, h_alg_indep_apply, ⟨total_coeff_degree, h_deg⟩, homogeneous_form_eval_diophantine_approximation_main_2⟩ := h
  refine ⟨MvPolynomial.rename ι H, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro h0
    apply h_alg_indep_apply
    apply MvPolynomial.rename_injective ι hι
    simpa using h0
  · exact (MvPolynomial.totalDegree_rename_le ι H).trans (total_coeff_degree.trans he)
  · rw [MvPolynomial.support_rename_of_injective hι,
      Finset.sum_image (fun a _ b _ hab => Finsupp.mapDomain_injective hι hab)]
    simp only [MvPolynomial.coeff_rename_mapDomain ι hι]
    exact h_deg.trans (Nat.pow_le_pow_right (by norm_num) he)
  · rw [MvPolynomial.aeval_rename]
    exact homogeneous_form_eval_diophantine_approximation_main_2

private theorem mean_log_abs_norm_nonneg {K : Type} [Field K] [NumberField K] (q : HeightOneSpectrum (𝓞 K)) :
    0 ≤ local_height_weight q :=
  Real.log_natCast_nonneg _

private theorem restricted_height_sum_upper_bound {K : Type} [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))
    (Δ : HeightOneSpectrum (𝓞 K) → ℕ) (x : K) :
    restricted_height_sum_restricted_height_spectrum_bounds S Δ x ≤ (∑ q ∈ S, (Δ q : ℝ) * local_height_weight q) / finrank ℚ K / 3 := by
  calc restricted_height_sum_restricted_height_spectrum_bounds S Δ x ≤ ∑ q ∈ S, (Δ q : ℝ) / 3 * local_height_weight q / finrank ℚ K :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun q _ _ =>
          div_nonneg (mul_nonneg (by positivity) (mean_log_abs_norm_nonneg q)) (by positivity)
    _ = _ := by
        rw [Finset.sum_div, Finset.sum_div]
        exact Finset.sum_congr rfl fun q _ => by ring

private theorem height_nonneg_restricted_height_spectrum_bounds {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ degree_weight_finsupp x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (by positivity)

private theorem valuation_div_brunn_minkowski_lattice {K : Type} [Field K] [NumberField K] (q : HeightOneSpectrum (𝓞 K)) {x y : K}
    (hx : x ≠ 0) (hy : y ≠ 0) : valuation_log_val q (x / y) = valuation_log_val q x - valuation_log_val q y := by
  unfold valuation_log_val
  rw [map_div₀, WithZero.log_div ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private theorem height_sum_bound_from_nonexistence {K : Type} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (Δ : HeightOneSpectrum (𝓞 K) → ℕ) (k E : ℕ) (T B : ℝ)
    (h_tau_4 : ∀ k' ≤ k, ∀ (s : K) (u : Fin k' → K), s ≠ 0 → (∀ j, u j ≠ 0 ∧ u j ≠ 1) →
      (∀ q ∉ S, valuation_log_val q s = 0 ∧ ∀ j, valuation_log_val q (u j) = 0) → degree_weight_finsupp s ≤ T → (∀ j, degree_weight_finsupp (u j) ≤ T) →
      ¬ has_small_degree_annihilator E (fun o : Option (Fin k') => o.elim s u) →
        (∑ q ∈ S, ∑ j, (max 0 (valuation_log_val q (u j - 1)) : ℝ) * local_height_weight q) / finrank ℚ K ≤ B)
    (v : Fin (k + 1) → K) (cons_le_sum_pairs : ∀ i, v i ≠ 0) (h_mem_set_5 : ∀ i, ∀ q ∉ S, valuation_log_val q (v i) = 0)
    (h_extra_36 : ¬ has_small_degree_annihilator E v) (house_one_le_one_house_function_and_theta_polynomials : ∀ j : Fin k, v j.succ ≠ 1) (hs : degree_weight_finsupp (v 0) ≤ T) :
    ∑ j ∈ (univ : Finset (Fin k)).filter (fun j => degree_weight_finsupp (v j.succ) ≤ T), restricted_height_sum_restricted_height_spectrum_bounds S Δ (v j.succ) ≤ B := by
  set J := (univ : Finset (Fin k)).filter (fun j => degree_weight_finsupp (v j.succ) ≤ T) with left_kernel_of_one_minus_eps
  set emb := J.orderEmbOfFin rfl
  set u : Fin #J → K := fun i => v (emb i).succ with hu
  have hsum : ∀ f : K → ℝ, ∑ j ∈ J, f (v j.succ) = ∑ i, f (u i) := by
    intro f
    calc ∑ j ∈ J, f (v j.succ) = ∑ j ∈ (univ : Finset (Fin #J)).map emb.toEmbedding, f (v j.succ) := by
          rw [Finset.map_orderEmbOfFin_univ J rfl]
      _ = ∑ i, f (u i) := Finset.sum_map _ _ _
  have h_left_kernel_4 : #J ≤ k := (Finset.card_filter_le _ _).trans (by simp)
  have hinj : Function.Injective
      (fun o : Option (Fin #J) => o.elim (0 : Fin (k + 1)) fun i => (emb i).succ) := by
    intro a b hab
    rcases a with _ | a <;> rcases b with _ | b
    · rfl
    · exact absurd (hab.symm : (emb b).succ = 0) (Fin.succ_ne_zero _)
    · exact absurd (hab : (emb a).succ = 0) (Fin.succ_ne_zero _)
    · exact congrArg some (emb.injective (Fin.succ_injective _ hab))
  have hcomp : (v ∘ fun o : Option (Fin #J) => o.elim (0 : Fin (k + 1)) fun i => (emb i).succ) =
      fun o : Option (Fin #J) => o.elim (v 0) u := by
    funext o
    cases o <;> rfl
  have key := h_tau_4 #J h_left_kernel_4 (v 0) u (cons_le_sum_pairs 0) (fun i => ⟨cons_le_sum_pairs _, house_one_le_one_house_function_and_theta_polynomials _⟩)
    (fun q hq => ⟨h_mem_set_5 0 q hq, fun i => h_mem_set_5 _ q hq⟩) hs
    (fun i => (Finset.mem_filter.1 (J.orderEmbOfFin_mem rfl i)).2)
    (fun h => h_extra_36 (injective_index_extension hinj le_rfl (by rw [hcomp]; exact h)))
  rw [hsum]
  refine le_trans ?_ key
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_div]
  refine (Finset.sum_le_sum fun q hq => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S) fun q _ _ =>
      div_nonneg (mul_nonneg (le_max_left _ _) (mean_log_abs_norm_nonneg q)) (by positivity))
  have h3 : (Δ q : ℤ) ≤ 3 * valuation_log_val q (u i - 1) := ((Finset.mem_filter.1 hq).2).resolve_left (house_one_le_one_house_function_and_theta_polynomials _)
  have h_g3_fixed : (Δ q : ℝ) ≤ 3 * (valuation_log_val q (u i - 1) : ℝ) := by exact_mod_cast h3
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (mean_log_abs_norm_nonneg q)
  exact le_max_of_le_right (by linarith)

private theorem height_one_spectrum_sum_bound_restricted_height_spectrum_bounds {K : Type} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (Δ : HeightOneSpectrum (𝓞 K) → ℕ) (k E : ℕ) (ρ T B : ℝ)
    (h_delta_bound_4 : 0 ≤ ρ) (hρ : ∀ x, restricted_height_sum_restricted_height_spectrum_bounds S Δ x ≤ ρ / 3) (hT : 0 < T) (hB : 0 ≤ B)
    (h_tau_4 : ∀ k' ≤ k, ∀ (s : K) (u : Fin k' → K), s ≠ 0 → (∀ j, u j ≠ 0 ∧ u j ≠ 1) →
      (∀ q ∉ S, valuation_log_val q s = 0 ∧ ∀ j, valuation_log_val q (u j) = 0) → degree_weight_finsupp s ≤ T → (∀ j, degree_weight_finsupp (u j) ≤ T) →
      ¬ has_small_degree_annihilator E (fun o : Option (Fin k') => o.elim s u) →
        (∑ q ∈ S, ∑ j, (max 0 (valuation_log_val q (u j - 1)) : ℝ) * local_height_weight q) / finrank ℚ K ≤ B)
    (v : Fin (k + 1) → K) (cons_le_sum_pairs : ∀ i, v i ≠ 0) (h_mem_set_5 : ∀ i, ∀ q ∉ S, valuation_log_val q (v i) = 0) :
    ∑ j : Fin k, restricted_height_sum_restricted_height_spectrum_bounds S Δ (v j.succ) ≤ B + k * ρ / 3 * ((if has_small_degree_annihilator E v then 1 else 0) +
      ∑ j : Fin k, (if v j.succ = 1 then 1 else 0) + degree_weight_finsupp (v 0) / T) +
      ρ / 3 * ∑ j : Fin k, degree_weight_finsupp (v j.succ) / T := by
  have hnn : 0 ≤ ∑ j : Fin k, degree_weight_finsupp (v j.succ) / T :=
    Finset.sum_nonneg fun j _ => div_nonneg (height_nonneg_restricted_height_spectrum_bounds _) hT.le
  have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : 0 ≤ (if has_small_degree_annihilator E v then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  have hi1 : 0 ≤ ∑ j : Fin k, (if v j.succ = 1 then (1 : ℝ) else 0) :=
    Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ degree_weight_finsupp (v 0) / T := div_nonneg (height_nonneg_restricted_height_spectrum_bounds _) hT.le
  have h_ceil_bound_4 : 0 ≤ (k : ℝ) * ρ / 3 := div_nonneg (mul_nonneg (Nat.cast_nonneg k) h_delta_bound_4) (by norm_num)
  have rho_existence : 0 ≤ ρ / 3 := by linarith
  by_cases ht_result : has_small_degree_annihilator E v ∨ (∃ j : Fin k, v j.succ = 1) ∨ T < degree_weight_finsupp (v 0)
  · have cubic_diophantine_bound_for_helper_fn : ∑ j : Fin k, restricted_height_sum_restricted_height_spectrum_bounds S Δ (v j.succ) ≤ k * ρ / 3 := by
      have := Finset.sum_le_card_nsmul (univ : Finset (Fin k)) (fun j => restricted_height_sum_restricted_height_spectrum_bounds S Δ (v j.succ)) (ρ / 3)
        fun j _ => hρ _
      simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      linarith
    have h1 : 1 ≤ (if has_small_degree_annihilator E v then (1 : ℝ) else 0) +
        ∑ j : Fin k, (if v j.succ = 1 then (1 : ℝ) else 0) + degree_weight_finsupp (v 0) / T := by
      rcases ht_result with h | ⟨j, hj⟩ | h
      · simp only [h, ↓reduceIte]
        linarith
      · have : (1 : ℝ) ≤ ∑ j : Fin k, (if v j.succ = 1 then (1 : ℝ) else 0) := by
          calc (1 : ℝ) = if v j.succ = 1 then 1 else 0 := by simp [hj]
            _ ≤ _ := Finset.single_le_sum (f := fun j : Fin k => if v j.succ = 1 then (1 : ℝ) else 0)
                (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ j)
        linarith
      · have : 1 < degree_weight_finsupp (v 0) / T := (one_lt_div hT).2 h
        linarith
    nlinarith [mul_le_mul_of_nonneg_left h1 h_ceil_bound_4, mul_nonneg rho_existence hnn]
  · push Not at ht_result
    obtain ⟨h_extra_36, house_one_le_one_house_function_and_theta_polynomials, hs⟩ := ht_result
    rw [← Finset.sum_filter_add_sum_filter_not (univ : Finset (Fin k)) (fun j => degree_weight_finsupp (v j.succ) ≤ T)]
    have h1 := height_sum_bound_from_nonexistence S Δ k E T B h_tau_4 v cons_le_sum_pairs h_mem_set_5 h_extra_36 house_one_le_one_house_function_and_theta_polynomials hs
    have h2 : ∑ j ∈ (univ : Finset (Fin k)).filter (fun j => ¬ degree_weight_finsupp (v j.succ) ≤ T),
        restricted_height_sum_restricted_height_spectrum_bounds S Δ (v j.succ) ≤ ρ / 3 * ∑ j : Fin k, degree_weight_finsupp (v j.succ) / T := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun j hj => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) fun j _ _ => mul_nonneg rho_existence (div_nonneg (height_nonneg_restricted_height_spectrum_bounds _) hT.le))
      have : 1 < degree_weight_finsupp (v j.succ) / T := (one_lt_div hT).2 (not_le.1 (Finset.mem_filter.1 hj).2)
      calc restricted_height_sum_restricted_height_spectrum_bounds S Δ (v j.succ) ≤ ρ / 3 := hρ _
        _ ≤ ρ / 3 * (degree_weight_finsupp (v j.succ) / T) := le_mul_of_one_le_right rho_existence this.le
    have hk : 0 ≤ (k : ℝ) * ρ / 3 * ((if has_small_degree_annihilator E v then 1 else 0) +
        ∑ j : Fin k, (if v j.succ = 1 then (1 : ℝ) else 0) + degree_weight_finsupp (v 0) / T) :=
      mul_nonneg h_ceil_bound_4 (by linarith)
    linarith

theorem average_height_ratio_bound {K : Type} [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))
    (Δ : HeightOneSpectrum (𝓞 K) → ℕ) (Γ : Finset K) (c₀ : K) (k E D R₀ : ℕ) (ρ T B : ℝ)
    (h0 : (0 : K) ∉ Γ) (hc₀ : c₀ ∈ Γ) (h_gamma_in_recurrence : ∀ c ∈ Γ, ∀ q ∉ S, valuation_log_val q c = valuation_log_val q c₀)
    (hR : R₀ ≤ #Γ) (hR₀ : 1 ≤ R₀)
    (hρ : ρ = (∑ q ∈ S, (Δ q : ℝ) * local_height_weight q) / finrank ℚ K) (hT : 0 < T) (hB : 0 ≤ B)
    (h_intro_var_32 : ∀ (U : Fin (k + 1) → Finset K) (R : ℕ), 1 ≤ R → (∀ j, R ≤ #(U j)) →
      (#((Fintype.piFinset U).filter fun u => has_small_degree_annihilator E u) : ℝ) * R ≤ D * #(Fintype.piFinset U))
    (h_tau_4 : ∀ k' ≤ k, ∀ (s : K) (u : Fin k' → K), s ≠ 0 → (∀ j, u j ≠ 0 ∧ u j ≠ 1) →
      (∀ q ∉ S, valuation_log_val q s = 0 ∧ ∀ j, valuation_log_val q (u j) = 0) → degree_weight_finsupp s ≤ T → (∀ j, degree_weight_finsupp (u j) ≤ T) →
      ¬ has_small_degree_annihilator E (fun o : Option (Fin k') => o.elim s u) →
        (∑ q ∈ S, ∑ j, (max 0 (valuation_log_val q (u j - 1)) : ℝ) * local_height_weight q) / finrank ℚ K ≤ B) :
    (k : ℝ) * ((∑ c ∈ Γ, restricted_height_sum_restricted_height_spectrum_bounds S Δ (c / c₀)) / #Γ) ≤
      B + k * ρ / 3 * ((D + k) / R₀) + 2 * k * ρ / (3 * T) * ((∑ c ∈ Γ, degree_weight_finsupp (c / c₀)) / #Γ) := by
  have hc0 : c₀ ≠ 0 := fun h => h0 (h ▸ hc₀)
  have h_measure_bound : ∀ c ∈ Γ, c ≠ 0 := fun c hc h => h0 (h ▸ hc)
  set Q := Γ.image (· / c₀) with hQ
  have hinj : Set.InjOn (· / c₀) (Γ : Set K) := fun a _ b _ h => (div_left_inj' hc0).1 h
  have h_roots_card_eq_degree : #Q = #Γ := Finset.card_image_of_injOn hinj
  have h_sum_zero : ∀ f : K → ℝ, ∑ x ∈ Q, f x = ∑ c ∈ Γ, f (c / c₀) := fun f =>
    Finset.sum_image fun a ha b hb h => hinj ha hb h
  have h_log_height_nonneg_2 : ∀ x ∈ Q, x ≠ 0 := by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
    exact div_ne_zero (h_measure_bound c hc) hc0
  have h_q_lt_two_pow : ∀ x ∈ Q, ∀ q ∉ S, valuation_log_val q x = 0 := by
    intro x hx q hq
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
    rw [valuation_div_brunn_minkowski_lattice q (h_measure_bound c hc) hc0, h_gamma_in_recurrence c hc q hq, sub_self]
  set P := Fintype.piFinset fun _ : Fin (k + 1) => Q with hP
  set N : ℕ := #Γ with card_def_2
  have hN : 1 ≤ N := hR₀.trans hR
  have h_pos_n : (0 : ℝ) < N := by exact_mod_cast hN
  have r0_pos : (0 : ℝ) < R₀ := by exact_mod_cast hR₀
  have h_second_10 : (#P : ℝ) = (N : ℝ) ^ (k + 1) := by
    rw [hP, Fintype.card_piFinset]
    simp [h_roots_card_eq_degree]
  have h_delta_bound_4 : 0 ≤ ρ := by
    rw [hρ]
    exact div_nonneg (Finset.sum_nonneg fun q _ => mul_nonneg (Nat.cast_nonneg _) (mean_log_abs_norm_nonneg q))
      (Nat.cast_nonneg _)
  have rho_existence : ∀ x, restricted_height_sum_restricted_height_spectrum_bounds S Δ x ≤ ρ / 3 := fun x => hρ ▸ restricted_height_sum_upper_bound S Δ x
  have hk_node_component : ∀ (f : K → ℝ) (i : Fin (k + 1)), ∑ v ∈ P, f (v i) = (N : ℝ) ^ k * ∑ c ∈ Γ, f (c / c₀) := by
    intro f i
    rw [hP, Fintype.sum_piFinset_apply, h_roots_card_eq_degree, h_sum_zero, nsmul_eq_mul]
    simp
  have h_extra_36 : (#(P.filter fun u => has_small_degree_annihilator E u) : ℝ) ≤ D * (N : ℝ) ^ k := by
    have := h_intro_var_32 (fun _ => Q) N hN (fun _ => h_roots_card_eq_degree.ge)
    rw [← hP, h_second_10, pow_succ, ← mul_assoc] at this
    exact le_of_mul_le_mul_right this h_pos_n
  have house_one_le_one_house_function_and_theta_polynomials : ∑ c ∈ Γ, (if c / c₀ = 1 then (1 : ℝ) else 0) ≤ 1 := by
    rw [Finset.sum_boole]
    exact_mod_cast Finset.card_le_one.2 fun a ha b hb => by
      rw [Finset.mem_filter, div_eq_one_iff_eq hc0] at ha hb
      rw [ha.2, hb.2]
  have existence_special_eigenvector := Finset.sum_le_sum fun v (boolean_component_weight : v ∈ P) =>
    height_one_spectrum_sum_bound_restricted_height_spectrum_bounds S Δ k E ρ T B h_delta_bound_4 rho_existence hT hB h_tau_4 v
      (fun i => h_log_height_nonneg_2 _ (Fintype.mem_piFinset.1 boolean_component_weight i)) (fun i => h_q_lt_two_pow _ (Fintype.mem_piFinset.1 boolean_component_weight i))
  set G := ∑ c ∈ Γ, restricted_height_sum_restricted_height_spectrum_bounds S Δ (c / c₀) with hG
  set lattice_reindexing_linear_maps := ∑ c ∈ Γ, degree_weight_finsupp (c / c₀) with hHs
  have hL : ∑ v ∈ P, ∑ j : Fin k, restricted_height_sum_restricted_height_spectrum_bounds S Δ (v j.succ) = k * ((N : ℝ) ^ k * G) := by
    rw [Finset.sum_comm]
    simp only [hk_node_component, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hG]
  have e1 : ∑ v ∈ P, (if has_small_degree_annihilator E v then (1 : ℝ) else 0) = #(P.filter fun u => has_small_degree_annihilator E u) := by
    rw [Finset.sum_boole]
  have e2 : ∑ v ∈ P, ∑ j : Fin k, (if v j.succ = 1 then (1 : ℝ) else 0) =
      k * ((N : ℝ) ^ k * ∑ c ∈ Γ, (if c / c₀ = 1 then (1 : ℝ) else 0)) := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ => hk_node_component (fun x => if x = 1 then (1 : ℝ) else 0) j.succ]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have eval_rename_sum_inr_eq_aeval_map : ∑ v ∈ P, degree_weight_finsupp (v 0) = (N : ℝ) ^ k * lattice_reindexing_linear_maps := hk_node_component degree_weight_finsupp 0
  have bounded_rational_projection_from_linear_map : ∑ v ∈ P, ∑ j : Fin k, degree_weight_finsupp (v j.succ) / T = k * ((N : ℝ) ^ k * lattice_reindexing_linear_maps) / T := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ => hk_node_component (fun x => degree_weight_finsupp x / T) j.succ]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.sum_div, ← hHs]
    ring
  have hRs : ∑ v ∈ P, (B + k * ρ / 3 * ((if has_small_degree_annihilator E v then 1 else 0) +
      ∑ j : Fin k, (if v j.succ = 1 then 1 else 0) + degree_weight_finsupp (v 0) / T) +
      ρ / 3 * ∑ j : Fin k, degree_weight_finsupp (v j.succ) / T) =
      B * #P + k * ρ / 3 * (∑ v ∈ P, (if has_small_degree_annihilator E v then (1 : ℝ) else 0) +
        ∑ v ∈ P, ∑ j : Fin k, (if v j.succ = 1 then (1 : ℝ) else 0) + (∑ v ∈ P, degree_weight_finsupp (v 0)) / T) +
      ρ / 3 * ∑ v ∈ P, ∑ j : Fin k, degree_weight_finsupp (v j.succ) / T := by
    simp only [Finset.sum_add_distrib, mul_add, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Finset.sum_div]
    ring
  rw [hL, hRs, e1, e2, eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_from_linear_map, h_second_10] at existence_special_eigenvector
  have ha : 0 ≤ (k : ℝ) * ρ / 3 := div_nonneg (mul_nonneg (Nat.cast_nonneg k) h_delta_bound_4) (by norm_num)
  have h_cast_left : 0 < (N : ℝ) ^ k := pow_pos h_pos_n k
  have h_sum_nonneg_2 : 0 ≤ lattice_reindexing_linear_maps := Finset.sum_nonneg fun c _ => height_nonneg_restricted_height_spectrum_bounds _
  have hm1 := mul_le_mul_of_nonneg_left h_extra_36 ha
  have exponential_inverse_for_level_two := mul_le_mul_of_nonneg_left house_one_le_one_house_function_and_theta_polynomials (mul_nonneg ha (mul_nonneg (Nat.cast_nonneg k) h_cast_left.le))
  have mixed_sub : (k : ℝ) * G * (N : ℝ) ^ k ≤
      (B * N + k * ρ / 3 * (D + k) + 2 * k * ρ / (3 * T) * lattice_reindexing_linear_maps) * (N : ℝ) ^ k := by
    have hT' : k * ρ / 3 * ((N : ℝ) ^ k * lattice_reindexing_linear_maps / T) + ρ / 3 * (k * ((N : ℝ) ^ k * lattice_reindexing_linear_maps) / T) =
        2 * k * ρ / (3 * T) * lattice_reindexing_linear_maps * (N : ℝ) ^ k := by
      field_simp
      ring
    have hB' : B * (N : ℝ) ^ (k + 1) = B * N * (N : ℝ) ^ k := by ring
    nlinarith [hm1, exponential_inverse_for_level_two, hT', hB']
  have second_order_expansion_identity_derivation_extension := le_of_mul_le_mul_right mixed_sub h_cast_left
  have mul_ineq : (k : ℝ) * ρ / 3 * ((D + k) / N) ≤ k * ρ / 3 * ((D + k) / R₀) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) r0_pos (by exact_mod_cast hR)) ha
  have log_height_division_bound : (k : ℝ) * (G / N) ≤ B + k * ρ / 3 * ((D + k) / N) + 2 * k * ρ / (3 * T) * (lattice_reindexing_linear_maps / N) := by
    rw [← sub_nonneg]
    have : B + k * ρ / 3 * ((D + k) / N) + 2 * k * ρ / (3 * T) * (lattice_reindexing_linear_maps / N) - k * (G / N) =
        (B * N + k * ρ / 3 * (D + k) + 2 * k * ρ / (3 * T) * lattice_reindexing_linear_maps - k * G) / N := by
      field_simp
    rw [this]
    exact div_nonneg (by linarith) h_pos_n.le
  linarith

theorem spectrum_weight_lower_bound {K : Type} [Field K] [NumberField K]
    (cls : Finset (Finset K)) (wt : Finset K → ℝ) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (Δ : HeightOneSpectrum (𝓞 K) → ℕ) (κ : ℝ) (R₀ : ℕ)
    (kernel_nonzero : ∀ Γ ∈ cls, Γ.Nonempty ∧ (0 : K) ∉ Γ)
    (hκ : ∀ q ∈ S, κ ≤ ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ *
        #((Γ ×ˢ Γ).filter fun p => p.1 = p.2 ∨ (Δ q : ℤ) ≤ 3 * valuation_log_val q (p.2 / p.1 - 1)) / (#Γ : ℝ) ^ 2) :
    κ * ((∑ q ∈ S, (Δ q : ℝ) * local_height_weight q) / finrank ℚ K) / 3 ≤
      ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (∑ c₀ ∈ Γ, ∑ c ∈ Γ, restricted_height_sum_restricted_height_spectrum_bounds S Δ (c / c₀)) / (#Γ : ℝ) ^ 2 := by
  have hw : ∀ q, 0 ≤ (Δ q : ℝ) / 3 * local_height_weight q / finrank ℚ K := fun q =>
    div_nonneg (mul_nonneg (by positivity) (Real.log_natCast_nonneg _)) (Nat.cast_nonneg _)
  have h_factorization_10 : ∀ Γ ∈ cls, ∑ c₀ ∈ Γ, ∑ c ∈ Γ, restricted_height_sum_restricted_height_spectrum_bounds S Δ (c / c₀) =
      ∑ q ∈ S, (#((Γ ×ˢ Γ).filter fun p => p.1 = p.2 ∨ (Δ q : ℤ) ≤ 3 * valuation_log_val q (p.2 / p.1 - 1)) : ℝ) *
        ((Δ q : ℝ) / 3 * local_height_weight q / finrank ℚ K) := by
    intro Γ hΓ
    have h0 := (kernel_nonzero Γ hΓ).2
    rw [← sum_product' (f := fun c₀ c => restricted_height_sum_restricted_height_spectrum_bounds S Δ (c / c₀))]
    simp only [restricted_height_sum_restricted_height_spectrum_bounds, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    congr 3
    refine filter_congr fun p hp => ?_
    have hp1 : p.1 ≠ 0 := fun h => h0 (h ▸ (mem_product.1 hp).1)
    rw [div_eq_one_iff_eq hp1, eq_comm]
  calc κ * ((∑ q ∈ S, (Δ q : ℝ) * local_height_weight q) / finrank ℚ K) / 3
      = ∑ q ∈ S, κ * ((Δ q : ℝ) / 3 * local_height_weight q / finrank ℚ K) := by
        rw [sum_div, mul_sum, sum_div]
        exact sum_congr rfl fun q _ => by ring
    _ ≤ ∑ q ∈ S, (∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ *
          #((Γ ×ˢ Γ).filter fun p => p.1 = p.2 ∨ (Δ q : ℤ) ≤ 3 * valuation_log_val q (p.2 / p.1 - 1)) / (#Γ : ℝ) ^ 2) *
          ((Δ q : ℝ) / 3 * local_height_weight q / finrank ℚ K) :=
        sum_le_sum fun q hq => mul_le_mul_of_nonneg_right (hκ q hq) (hw q)
    _ = ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (∑ c₀ ∈ Γ, ∑ c ∈ Γ, restricted_height_sum_restricted_height_spectrum_bounds S Δ (c / c₀)) / (#Γ : ℝ) ^ 2 := by
        simp_rw [sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun Γ hΓ => ?_
        rw [h_factorization_10 Γ (mem_filter.1 hΓ).1, mul_sum, sum_div]
        exact sum_congr rfl fun q _ => by ring

end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.restricted_height_spectrum_bounds
