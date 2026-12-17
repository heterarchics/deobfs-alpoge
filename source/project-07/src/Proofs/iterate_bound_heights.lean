module
public import Proofs.power_series_hom_ext

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial IntermediateField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds

private theorem x_pow_div_implies_x_pow_pred_div_derivative {R : Type} [CommRing R] {f : PowerSeries R} {L : ℕ}
    (h : PowerSeries.X ^ L ∣ f) : PowerSeries.X ^ (L - 1) ∣ PowerSeries.derivative (R := R) f := by
  rw [PowerSeries.X_pow_dvd_iff] at h ⊢
  intro k hk
  rw [PowerSeries.coeff_derivative, h (k + 1) (by omega), zero_mul]

private theorem natDegree_le_of_le {k : Type} [Field k] {W : k[X][X]} {a b : ℕ} (h : bounded_bivariate_polynomial W a)
    (hab : a ≤ b) : bounded_bivariate_polynomial W b :=
  ⟨h.1.trans hab, fun i => (h.2 i).trans hab⟩

private theorem preserved_under_mul_pow {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
    {t y f : K} {g i : ℕ} {H : ℝ} (hf : homogeneous_eval_membership_relation F t y g H f) (hi : i ≤ g) :
    homogeneous_eval_membership_relation F t y (g + g) H (t ^ i * f) := by
  obtain ⟨A, B, hB, hA, h_l1_norm_height, h_remaining_5, h_m_bound, heq⟩ := hf
  have h0 : ht (0 : F) ≤ H := by
    have := h_m_bound (B.natDegree + 1)
    rwa [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)] at this
  refine ⟨Polynomial.C (Polynomial.X ^ i) * A, B, hB, ⟨?_, fun k => ?_⟩, by omega, fun k j => ?_,
    h_m_bound, ?_⟩
  · exact (Polynomial.natDegree_C_mul_le _ _).trans (hA.1.trans (by omega))
  · rw [Polynomial.coeff_C_mul]
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_X_pow]
    have := hA.2 k
    omega
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    split_ifs
    · exact h_remaining_5 _ _
    · exact h0
  · rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, ← mul_assoc, mul_comm (aeval t B), mul_assoc, heq]
    simp

private theorem g_at_least_x_plus_two {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (x : ℕ) : x + 2 ≤ G x :=
  (Nat.le_self_pow (by omega) _).trans (hG.2 x)

private theorem iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) : ∀ k x, x ≤ G^[k] x
  | 0, _ => le_rfl
  | k + 1, x => by
    rw [Function.iterate_succ_apply']
    exact (iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg hG k x).trans ((Nat.le_add_right _ 2).trans (g_at_least_x_plus_two hG _))

private theorem iterate_monotone_teichmuller_lift_construction_3 {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {k l : ℕ} (h : k ≤ l) (x : ℕ) :
    G^[k] x ≤ G^[l] x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Function.iterate_add_apply]
  exact hG.1.iterate k (iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg hG d x)

private theorem lift_iterate_bound_heights_valuations_kahler {G G' : ℕ → ℕ} (hL : Lift G G') (g D₀ m : ℕ)
    (hm : m ≤ (g + 1) * (D₀ + 1)) : G (G^[3] (g + g + m)) + 2 ≤ G' (g + D₀) := by
  have hG := hL.1
  have h1 : g + g + m ≤ G (g + D₀) := by
    refine le_trans ?_ (hG.2 (g + D₀))
    calc g + g + m ≤ (g + D₀ + 2) ^ 2 := by nlinarith
      _ ≤ (g + D₀ + 2) ^ (g + D₀ + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : G^[4] (g + g + m) ≤ G^[5] (g + D₀) := by
    rw [Function.iterate_succ_apply G 4 (g + D₀)]
    exact hG.1.iterate 4 h1
  calc G (G^[3] (g + g + m)) + 2 = G^[4] (g + g + m) + 2 := by
        rw [Function.iterate_succ_apply' G 3]
    _ ≤ G (G^[4] (g + g + m)) := g_at_least_x_plus_two hG _
    _ ≤ G (G^[5] (g + D₀)) := hG.1 h2
    _ = G^[6] (g + D₀) := (Function.iterate_succ_apply' G 5 _).symm
    _ ≤ G^[99] (g + D₀) := iterate_monotone_teichmuller_lift_construction_3 hG (by norm_num) _
    _ ≤ G' (g + D₀) := hL.2 _

public theorem main_theorem_conjunction_instance : main_theorem_conjunction_heights_valuations_kahler := by
  intro h_g_intro polynomial_evaluation_main_result h_log_bound_3 intro_hypothesis_3 limit_hypothesis limit_of_frobenius_twists h_extra_40 hAlg _ h_tl_upper_bound h_approximation G G' h_inj_result _ h_intro_73 F K
    _ _ _ _ 𝓑 P₀ y g D₀ H q P z h_intro_33 intro_context h_intro_65 h_intro_44 v hg_intro_var
  classical
  have : CharZero (AlgebraicClosure F) :=
    charZero_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective
  have hG := h_inj_result.1
  set n := Fintype.card 𝓑.witt_polynomial_data_index_type with hn
  set D₁ := G' (g + D₀) with obtain_extra
  have h_eventually_2 : D₀ ≤ D₁ :=
    (by omega : D₀ ≤ g + D₀).trans ((iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg hG 99 _).trans (h_inj_result.2 _))
  have ht : ∀ j, 𝓑.t ∈ (q j).1 := fun j => ((intro_context j).2.2 𝓑.t (Or.inl rfl)).1
  have hy : ∀ j, y ∈ (q j).1 := fun j => ((intro_context j).2.2 y (Or.inr (Or.inl rfl))).1
  have hs : ∀ j b, 𝓑.s b ∈ (q j).1 := fun j b =>
    mul_mem (pow_mem (ht j) _) ((intro_context j).2.2 _ (Or.inr (Or.inr (Or.inr ⟨b.1, rfl⟩)))).1
  obtain ⟨S, hSc, hSd⟩ := h_g_intro h_tl_upper_bound F K 𝓑 y H q P z intro_context h_intro_65 h_intro_44 v
  obtain ⟨ψ, u, φ, h_tendsto, psi_zero_eq, h_finsupp_weight, hψs, hφ, h_card_phi_le_h⟩ :=
    polynomial_evaluation_main_result F K 𝓑 y H q P z v S intro_context h_intro_65 h_intro_44 hSc hSd
  have hu0 : ∀ j, PowerSeries.constantCoeff (u j) =
      algebraMap F (AlgebraicClosure F) (valuation_apply_x (q j) 𝓑.t) := by
    intro j
    have := psi_zero_eq j ⟨_, ht j⟩
    rw [h_tendsto j (ht j)] at this
    exact this
  have hK : ∀ e, ∃ p r : (AlgebraicClosure F)[X], e ≤ n → r.coeff 0 = 1 ∧ p.natDegree ≤ D₀ ∧
      r.natDegree ≤ D₀ ∧ PowerSeries.X ^ D₁ ∣ (r : PowerSeries _) * φ e - (p : PowerSeries _) := by
    intro e
    by_cases he : e ≤ n
    · obtain ⟨p, r, h⟩ := h_extra_40 _ (φ e) D₀ D₁ h_eventually_2 fun D h1 h2 => by
        have := h_card_phi_le_h e he D
        rw [hg_intro_var e he D h1 h2] at this
        exact this.symm
      exact ⟨p, r, fun _ => h⟩
    · exact ⟨0, 1, fun h => absurd h he⟩
  choose p r hpr using hK
  obtain ⟨σ, hσ⟩ := h_log_bound_3 (AlgebraicClosure F) 𝓑.witt_polynomial_data_index_type u D₀ D₁ p r
    (fun i j h => by
      simp only [hu0] at h
      exact h_intro_65.1 ((algebraMap F (AlgebraicClosure F)).injective h))
    (fun j e he h => by
      rw [hu0] at h
      apply h_intro_65.2.1 j e he
      apply (algebraMap F (AlgebraicClosure F)).injective
      rw [h, map_natCast])
    (fun e he => by
      obtain ⟨hr0, hp, hr, hd⟩ := hpr e he
      refine ⟨hr0, hp, hr, ?_⟩
      rw [show (r e : PowerSeries _) * ∏ j, ((e : PowerSeries _) - u j) - (p e : PowerSeries _) *
          ∏ j, -u j = ((r e : PowerSeries _) * φ e - (p e : PowerSeries _)) *
          ∏ j, -u j by rw [← hφ e he]; ring]
      exact dvd_mul_of_dvd_left hd _)
  choose W hW using fun j => (hσ j).2.2
  have hT := fun j => intro_hypothesis_3 h_approximation F K 𝓑 (q j) (AlgebraicClosure F) (ht j) (σ j) (intro_context j).1
    (by rw [(hσ j).2.1, hu0])
  choose χ h_chi_ne_zero h_embed_exists comp_ring_hom_eq_2 h_t_choice h_extra_2 h_chi using hT
  have h_log_height_bound_5 : ∀ j f, PowerSeries.X ^ D₁ ∣ ψ j f - χ j f := fun j =>
    h_chi j (ψ j) D₁ (psi_zero_eq j) (fun f h => by rw [h_tendsto j (ht j)]; exact h_finsupp_weight j f h)
      (by rw [h_tendsto j (ht j)]; exact dvd_sub_comm.mp (hσ j).1)
  set m := (n + 1) * (D₀ + 1) with hm
  have filter_eval_clear_denominator : m ≤ (g + 1) * (D₀ + 1) := Nat.mul_le_mul_right _ (by have := h_intro_33.card_le; omega)
  set N := G^[3] (g + g + m) with hN
  have h_alpha_coord_eq : g + g + m ≤ N := iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg hG 3 _
  have h_divisibility_2 : 2 ≤ N := by
    have eval_rename_sum_inr_eq_aeval_map : G^[3] (g + g + m) = G (G^[2] (g + g + m)) := Function.iterate_succ_apply' G 2 _
    have := g_at_least_x_plus_two hG (G^[2] (g + g + m))
    omega
  have h_g_le_n_2 : G m ≤ N :=
    (hG.1 (by omega : m ≤ g + g + m)).trans (iterate_monotone_teichmuller_lift_construction_3 hG (by norm_num : 1 ≤ 3) _)
  have hSA := limit_hypothesis G hG h_intro_73
  have hβ : ∀ b, ∑ j, χ j ⟨_, hs j b⟩ * PowerSeries.derivative (R := AlgebraicClosure F) (σ j) =
      PowerSeries.C (v b) := by
    intro b
    set β := ∑ j, χ j ⟨_, hs j b⟩ * PowerSeries.derivative (R := AlgebraicClosure F) (σ j) -
      PowerSeries.C (v b) with h_degree_bound_19
    suffices β = 0 from sub_eq_zero.mp this
    have hdvd : PowerSeries.X ^ (D₁ - 1) ∣ β := by
      have : β = ∑ j, ((χ j ⟨_, hs j b⟩ - ψ j ⟨_, hs j b⟩) *
          PowerSeries.derivative (R := AlgebraicClosure F) (σ j) +
          ψ j ⟨_, hs j b⟩ * PowerSeries.derivative (R := AlgebraicClosure F) (σ j - u j)) := by
        rw [h_degree_bound_19, ← hψs b (fun j => hs j b), ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_sub]
        ring
      rw [this]
      refine Finset.dvd_sum fun j _ => dvd_add (dvd_mul_of_dvd_left ?_ _)
        ((x_pow_div_implies_x_pow_pred_div_derivative (hσ j).1).mul_left _)
      exact (pow_dvd_pow _ (Nat.sub_le D₁ 1)).trans (dvd_sub_comm.mp (h_log_height_bound_5 j _))
    obtain ⟨-, -, h3⟩ := h_intro_73 (AlgebraicClosure F) N
    obtain ⟨-, h2, -⟩ := h_intro_73 (AlgebraicClosure F) m
    obtain ⟨h1, -, -⟩ := h_intro_73 (AlgebraicClosure F) (G N)
    let c : 𝓑.witt_polynomial_data_index_type → PowerSeries (AlgebraicClosure F) := fun j =>
      if PowerSeries.derivative (R := AlgebraicClosure F) (σ j) = 0 then 0 else χ j ⟨_, hs j b⟩
    let d : 𝓑.witt_polynomial_data_index_type → PowerSeries (AlgebraicClosure F) := fun j =>
      PowerSeries.derivative (R := AlgebraicClosure F) (σ j)
    have hcd : ∑ j, c j * d j = ∑ j, χ j ⟨_, hs j b⟩ *
        PowerSeries.derivative (R := AlgebraicClosure F) (σ j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hz : PowerSeries.derivative (R := AlgebraicClosure F) (σ j) = 0
      · simp [c, d, hz]
      · simp [c, d, hz]
    have hA : ∀ x : 𝓑.witt_polynomial_data_index_type ⊕ 𝓑.witt_polynomial_data_index_type, ∃ V : (AlgebraicClosure F)[X][X], V ≠ 0 ∧ bounded_bivariate_polynomial V N ∧
        V.eval₂ Polynomial.coeToPowerSeries.ringHom (Sum.elim c d x) = 0 := by
      rintro (j | j)
      · by_cases hz : PowerSeries.derivative (R := AlgebraicClosure F) (σ j) = 0
        · refine ⟨Polynomial.X, Polynomial.X_ne_zero, ⟨by rw [Polynomial.natDegree_X]; omega,
            fun i => ?_⟩, by simp [c, hz]⟩
          rw [Polynomial.coeff_X]
          split_ifs <;> simp
        · have := hSA F K P₀ 𝓑.t y (q j) (AlgebraicClosure F) (χ j) (g + g) m H (𝓑.s b) (ht j)
            (hs j b) (hy j) h_intro_33.model (natDegree_le_of_le h_intro_33.degree (by omega))
            (preserved_under_mul_pow (h_intro_33.basis b.1).2 (by have := b.2.isLt; have := h_intro_33.degree_index_bound b.1; omega))
            (comp_ring_hom_eq_2 j) (h_extra_2 j hz) ⟨W j, (hW j).1, (hW j).2.1, by rw [h_chi_ne_zero j]; exact (hW j).2.2⟩
          simp only [Sum.elim_inl, c, hz, ↓reduceIte]
          exact this
      · obtain ⟨V, hV0, deriv_norm_bound, h_diff_on_entries⟩ := h2 (σ j) ⟨W j, (hW j).1, (hW j).2.1, (hW j).2.2⟩
        exact ⟨V, hV0, natDegree_le_of_le deriv_norm_bound h_g_le_n_2, h_diff_on_entries⟩
    let eqv := Fintype.equivFin (𝓑.witt_polynomial_data_index_type ⊕ 𝓑.witt_polynomial_data_index_type)
    let a : Fin (Fintype.card (𝓑.witt_polynomial_data_index_type ⊕ 𝓑.witt_polynomial_data_index_type)) → PowerSeries (AlgebraicClosure F) :=
      fun i => Sum.elim c d (eqv.symm i)
    let p₀ : MvPolynomial (Fin (Fintype.card (𝓑.witt_polynomial_data_index_type ⊕ 𝓑.witt_polynomial_data_index_type))) (AlgebraicClosure F) :=
      ∑ j, MvPolynomial.X (eqv (.inl j)) * MvPolynomial.X (eqv (.inr j)) - MvPolynomial.C (v b)
    have hp₀ : MvPolynomial.aeval a p₀ = ∑ j, c j * d j - PowerSeries.C (v b) := by
      simp [p₀, a]
    have p0_deg_le_two : p₀.totalDegree ≤ 2 := by
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (by simp))
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      simp [MvPolynomial.totalDegree_X]
    have beta_le_a := h3 _ a (Polynomial.X - Polynomial.C p₀) β
      (by have := h_intro_33.card_le; rw [Fintype.card_sum]; omega) (fun i => hA (eqv.symm i))
      (by rw [Polynomial.natDegree_X_sub_C]; omega)
      (fun k => by
        rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
        refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
        · split_ifs <;> simp
        · split_ifs
          · exact p0_deg_le_two.trans h_divisibility_2
          · simp)
      (by
        rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
        exact Polynomial.X_sub_C_ne_zero _)
      (by
        rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
        change β - MvPolynomial.aeval a p₀ = 0
        rw [hp₀, hcd, sub_self])
    refine h1 β beta_le_a ((pow_dvd_pow _ ?_).trans hdvd)
    have := lift_iterate_bound_heights_valuations_kahler h_inj_result g D₀ m filter_eval_clear_denominator
    rw [← hN, ← obtain_extra] at this
    omega
  exact limit_of_frobenius_twists hAlg F K 𝓑 (AlgebraicClosure F) (fun j => (q j).1) χ v ht hs (fun j => (intro_context j).1)
    h_intro_33.smooth comp_ring_hom_eq_2 (fun j f => by rw [h_chi_ne_zero j]; exact h_t_choice j f _)
    (fun j => by rw [h_chi_ne_zero j]; exact h_extra_2 j)
    (fun j => ⟨W j, (hW j).1, by rw [h_chi_ne_zero j]; exact (hW j).2.2⟩)
    (fun b => by simp only [h_chi_ne_zero]; exact hβ b)

end valuation_height_bounds_4.heights_valuations_kahler
