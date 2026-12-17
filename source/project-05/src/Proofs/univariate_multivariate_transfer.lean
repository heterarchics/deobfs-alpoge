module
public import Proofs.power_divisibility_squarefree

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4

open Polynomial Finset Filter

private theorem mv_eval_univariate (f : ℤ[X]) (x : Fin 1 → ℤ) :
    MvPolynomial.eval x (univariate_to_multivariate_embedding_local_density_root_counting f) = f.eval (x 0) := by
  rw [univariate_to_multivariate_embedding_local_density_root_counting, Polynomial.aeval_def, Polynomial.hom_eval₂, MvPolynomial.eval_X,
    show (MvPolynomial.eval x).comp (algebraMap ℤ (MvPolynomial (Fin 1) ℤ)) = RingHom.id ℤ
      from RingHom.ext_int _ _, Polynomial.eval₂_id]

private theorem fin1_interval_count_bijection (a b : Fin 1 → ℤ) (s : Finset ℤ)
    (hs : ∀ m, m ∈ s ↔ a 0 ≤ m ∧ m ≤ b 0) (P : (Fin 1 → ℤ) → Prop) (Q : ℤ → Prop)
    {hP : DecidablePred P} {hQ : DecidablePred Q} (hPQ : ∀ x, P x ↔ Q (x 0)) :
    #{x ∈ Icc a b | P x} = #{m ∈ s | Q m} := by
  refine Finset.card_bij (fun x _ => x 0) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢
    exact ⟨(hs _).2 ⟨Pi.le_def.1 hx.1.1 0, Pi.le_def.1 hx.1.2 0⟩, (hPQ x).1 hx.2⟩
  · intro x _ y _ h
    funext i
    rw [Subsingleton.elim i 0]
    exact h
  · intro m hm
    simp only [Finset.mem_filter] at hm
    have hm' := (hs m).1 hm.1
    refine ⟨fun _ => m, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_Icc, Pi.le_def]
    refine ⟨⟨fun i => ?_, fun i => ?_⟩, (hPQ _).2 hm.2⟩
    · rw [Subsingleton.elim i 0]
      exact hm'.1
    · rw [Subsingleton.elim i 0]
      exact hm'.2

private theorem fin1_interval_card_eq_finset (a b : Fin 1 → ℤ) (s : Finset ℤ)
    (hs : ∀ m, m ∈ s ↔ a 0 ≤ m ∧ m ≤ b 0) : #(Icc a b) = #s := by
  classical
  simpa using fin1_interval_count_bijection a b s hs (fun _ => True) (fun _ => True) (hP := inferInstance)
    (hQ := inferInstance) (fun _ => Iff.rfl)

private theorem mv_coefficient_preservation_divisibility_count (f : ℤ[X]) (q : ℕ) :
    count_divisible_by_q (univariate_to_multivariate_embedding_local_density_root_counting f) q = count_divisibility_mod_p_k f q := by
  unfold count_divisible_by_q count_divisibility_mod_p_k
  rw [fin1_interval_count_bijection _ _ ((range q).map Nat.castEmbedding) ?_ _
      (fun m => (q : ℤ) ∣ f.eval m) (fun x => by rw [mv_eval_univariate]),
    Finset.filter_map, Finset.card_map]
  · rfl
  · intro m
    simp only [Finset.mem_map, Finset.mem_range, Nat.castEmbedding_apply, Pi.zero_apply]
    constructor
    · rintro ⟨n, hn, rfl⟩
      omega
    · intro h
      exact ⟨m.toNat, by omega, by omega⟩

private theorem mv_degree_preservation_singular_series_density (f : ℤ[X]) (k : ℕ) :
    infimum_density (univariate_to_multivariate_embedding_local_density_root_counting f) k = singular_series_density f k := by
  unfold infimum_density product_density_up_to_z density_nondivisible_by_p_k singular_series_density
  simp only [mv_coefficient_preservation_divisibility_count, mul_one]

private theorem mv_property_transfer (f : ℤ[X]) (hf : large_prime_square_divisor_upper_bound f) :
    box_upper_density_bound_multivar (univariate_to_multivariate_embedding_local_density_root_counting f) := by
  intro η hη δ hδ
  obtain ⟨z, X₀, hX⟩ := hf (η / 2) (by positivity) δ hδ
  refine ⟨z, max X₀ 2, fun X hX' a b hab => ?_⟩
  obtain ⟨ha, hb, depth_bound_hypothesis⟩ := hab 0
  have hX2 : 2 ≤ X := le_trans (le_max_right _ _) hX'
  have h_x_lower_bound_2 : 0 ≤ X ^ η := Real.rpow_nonneg (by linarith) _
  have hba : 0 ≤ b 0 - a 0 := by exact_mod_cast le_trans h_x_lower_bound_2 depth_bound_hypothesis
  set H : ℕ := (b 0 - (a 0 - 1)).toNat with hH
  have h_obtained_result : (H : ℤ) = b 0 - (a 0 - 1) := Int.toNat_of_nonneg (by omega)
  have h_h_eq : (H : ℝ) = (b 0 : ℝ) - a 0 + 1 := by
    have := congrArg (Int.cast : ℤ → ℝ) h_obtained_result
    push_cast at this
    linarith
  have house_pow_le_pow_house : (X + 1) ^ (η / 2) ≤ X ^ η := by
    have hsq : (X ^ 2) ^ (η / 2) = X ^ η := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      congr 1
      push_cast
      ring
    rw [← hsq]
    exact Real.rpow_le_rpow (by linarith) (by nlinarith) (by positivity)
  have h_factorization_7 := hX (X + 1) (by linarith [le_max_left X₀ 2]) (a 0 - 1) H
    (by push_cast; linarith) (by push_cast; rw [h_h_eq]; linarith)
    (by push_cast at depth_bound_hypothesis; rw [h_h_eq]; linarith)
  have hs : ∀ m, m ∈ Ioc (a 0 - 1) (a 0 - 1 + H) ↔ a 0 ≤ m ∧ m ≤ b 0 := by
    intro m
    simp only [Finset.mem_Ioc]
    omega
  have hcard : #(Icc a b) = H := by
    rw [fin1_interval_card_eq_finset a b _ hs, Int.card_Ioc]
    omega
  unfold count_large_square_divisor
  rw [fin1_interval_count_bijection a b _ hs _ (fun m => ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℤ) ^ 2 ∣ f.eval m)
    (fun x => by rw [mv_eval_univariate]), hcard]
  exact h_factorization_7

private theorem eventually_lower_bound_and_power_inequality (η X₀ : ℝ) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, X₀ ≤ 2 * (N : ℝ) ∧ (2 : ℝ) ^ (η / 2) + 1 ≤ (N : ℝ) ^ (η / 2) :=
  ((tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).eventually_ge_atTop X₀).and
    (((tendsto_rpow_atTop (by positivity : 0 < η / 2)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop _)

private theorem hypothesis_implies_property (f : ℤ[X]) (k : ℕ)
    (hF : box_asymptotic_density_multivar (univariate_to_multivariate_embedding_local_density_root_counting f) k) : short_interval_asymptotic_density f k := by
  intro η hη δ hδ
  obtain ⟨X₀, hX⟩ := hF (η / 2) (by positivity) δ hδ
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (eventually_lower_bound_and_power_inequality η X₀ hη)
  refine ⟨N₀, fun N H hN nat_le_mul_height hHN => ?_⟩
  obtain ⟨h_divisibility_2, h_det_norm_lower_bound⟩ := hN₀ N hN
  have threshold_le_n : (H : ℝ) ≤ N := by exact_mod_cast hHN
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ N := N.cast_nonneg
  have height_eq_one_when_in_ring : 1 ≤ (N : ℝ) ^ (η / 2) := by
    have : (0 : ℝ) < 2 ^ (η / 2) := by positivity
    linarith
  have hsq : (N : ℝ) ^ η = (N : ℝ) ^ (η / 2) * (N : ℝ) ^ (η / 2) := by
    rw [← Real.rpow_add' valuation_bound_submodule_2 (by positivity)]
    ring_nf
  have hmul : (2 * (N : ℝ)) ^ (η / 2) = (2 : ℝ) ^ (η / 2) * (N : ℝ) ^ (η / 2) :=
    Real.mul_rpow (by norm_num) valuation_bound_submodule_2
  have h_liminf_bound : box_symmetric_with_width (2 * (N : ℝ)) (η / 2) (fun _ : Fin 1 => (N : ℤ) + 1)
      (fun _ : Fin 1 => (N : ℤ) + H) := by
    intro i
    refine ⟨by push_cast; linarith, by push_cast; linarith, ?_⟩
    push_cast
    rw [hmul]
    nlinarith [mul_le_mul_of_nonneg_right h_det_norm_lower_bound (by linarith : (0 : ℝ) ≤ (N : ℝ) ^ (η / 2))]
  have key := hX (2 * N) h_divisibility_2 _ _ h_liminf_bound
  have hs : ∀ m, m ∈ Ioc (N : ℤ) (N + H) ↔
      (fun _ : Fin 1 => (N : ℤ) + 1) 0 ≤ m ∧ m ≤ (fun _ : Fin 1 => (N : ℤ) + H) 0 := by
    intro m
    simp only [Finset.mem_Ioc]
    omega
  have hcard : #(Icc (fun _ : Fin 1 => (N : ℤ) + 1) (fun _ => (N : ℤ) + H)) = H := by
    rw [fin1_interval_card_eq_finset _ _ _ hs, Int.card_Ioc]
    omega
  unfold count_k_power_free_values at key
  rw [fin1_interval_count_bijection _ _ _ hs _ (fun m => k_th_power_free k (f.eval m))
    (fun x => by rw [mv_eval_univariate]), hcard,
    mv_degree_preservation_singular_series_density] at key
  exact key

theorem polynomial_degree_bound_main_result : polynomial_degree_bound_property := fun f =>
  ⟨mv_property_transfer f, fun k _ => hypothesis_implies_property f k⟩

end valuation_height_bounds_4
