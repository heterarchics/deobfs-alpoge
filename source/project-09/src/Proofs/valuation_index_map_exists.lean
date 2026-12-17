module
public import Proofs.valuation_subring_eval
public import Proofs.valuation_ring_homomorphism

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_counting_lift.lift_preserves_main_bound
open diophantine_approximation_height_bounds NumberField MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.adelic_transcendence_setup
variable {G : ℕ → ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}

private theorem val_zero_eq_zero_valuation_approximation_bounds_3_3 {K F' : Type} [Field K] [Field F'] (z : valuation_data_diophantine_approximation_framework_2 K F') :
    z.val 0 = 0 := by
  simp only [valuation_data_diophantine_approximation_framework_2.val, z.A.zero_mem, ↓reduceDIte]
  exact map_zero z.φ

theorem exists_index_map_with_unit_valuation (hG : good_function_structure_probabilistic_independence_bounds G) (mem_v : transcendence_height_bounds.valuation_lower_bound_approximation_derivation_extension G)
    (hind : AlgebraicIndependent ℚ (P.x ∘ T)) {g₁ m k t N : ℕ} {u : Fin t → P.K} {f : Fin N → P.K}
    (hF : bounded_orthonormal_frame P m k u f) (log_height_upper_bound_height_bounds_and_monotonicity : field_extension_data P T g₁ m k u f) {F : Type} [Field F] [NumberField F]
    (z : valuation_data_diophantine_approximation_framework_2 P.K F) (hz : exponent_bound_membership (G g₁) (P.x ∘ T) z) (w : FinitePlace F)
    (hN : ∀ N' : ℕ, 0 < N' → N' ≤ G g₁ → w (N' : F) = 1)
    (hD : ¬ height_bound_specialization.bad_finite_place_condition P (fun b => z.val (P.x b)) w) :
    ∃ I : Fin P.n → Fin t, P.determinant_ratio (u ∘ I) ≠ 0 ∧ ∀ l, w (z.val (u (I l))) = 1 := by
  classical
  obtain ⟨b, hb⟩ := Finite.exists_max fun b => w (z.val (P.x b))
  obtain ⟨j, hj0, hj1⟩ := exists_nonvanishing_eval_with_unit_norm hG log_height_upper_bound_height_bounds_and_monotonicity z hz w hD b hb
  by_contra hcon
  set U : Set (Fin t) := {l | w (z.val (u l)) = 1} with submatrix_def
  have hU : ∀ I : Fin P.n → Fin t, (∀ l, I l ∈ U) → P.determinant_ratio (u ∘ I) = 0 := by
    intro I hI
    by_contra left_kernel_of_one_minus_eps
    exact hcon ⟨I, left_kernel_of_one_minus_eps, hI⟩
  have hUc : Fintype.card U ≤ t := by
    exact (Fintype.card_le_of_injective (Subtype.val : U → Fin t) Subtype.val_injective).trans
      (Fintype.card_fin t).le
  have hcard := log_height_upper_bound_height_bounds_and_monotonicity.card
  let a : Fin (P.M + 1) ⊕ Unit ⊕ U ⊕ U → P.K :=
    Sum.elim (fun i => P.x i / P.x b)
      (Sum.elim (fun _ => (aeval (fun i => P.x i / P.x b) (P.g j))⁻¹)
        (Sum.elim (fun l => u l) fun l => (u l)⁻¹))
  let c : ↥Uᶜ → P.K := fun l => if w (z.val (u l)) < 1 then u l else (u l)⁻¹
  have hFa : (alg_indep_from_pair P T hind).good_tuple_structure_truncated_gauge_approximation g₁ a := by
    refine ⟨?_, ?_, ?_⟩
    · change Fintype.card (Fin P.n) ≤ g₁
      simp only [Fintype.card_fin]
      omega
    · simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
      omega
    · rintro (i | _ | l | l)
      · exact log_height_upper_bound_height_bounds_and_monotonicity.ratio i b
      · exact (log_height_upper_bound_height_bounds_and_monotonicity.form j b).2
      · exact (log_height_upper_bound_height_bounds_and_monotonicity.unit l).1
      · exact (log_height_upper_bound_height_bounds_and_monotonicity.unit l).2
  have hFc : (alg_indep_from_pair P T hind).good_tuple_structure_truncated_gauge_approximation g₁ c := by
    refine ⟨?_, ?_, ?_⟩
    · change Fintype.card (Fin P.n) ≤ g₁
      simp only [Fintype.card_fin]
      omega
    · have : Fintype.card ↥Uᶜ ≤ t := by
        exact (Fintype.card_le_of_injective (Subtype.val : ↥Uᶜ → Fin t) Subtype.val_injective).trans
          (Fintype.card_fin t).le
      omega
    · intro l
      change bounded_dependence_with_constant g₁ (P.x ∘ T) (if w (z.val (u l)) < 1 then u l else (u l)⁻¹)
      split_ifs
      · exact (log_height_upper_bound_height_bounds_and_monotonicity.unit l).1
      · exact (log_height_upper_bound_height_bounds_and_monotonicity.unit l).2
  have complex_sign_to_zmod2 : ∀ O : ValuationSubring (AlgebraicClosure P.K),
      (∀ q : ℚ, (q : AlgebraicClosure P.K) ∈ O) → (∀ i, algebraMap P.K _ (a i) ∈ O) →
      ∃ k, 1 ≤ O.valuation (algebraMap P.K _ (c k)) := by
    intro O hQ ha
    let h_valuation_subring : ValuationSubring P.K := O.comap (algebraMap P.K (AlgebraicClosure P.K))
    have hmem : ∀ d : P.K, d ∈ h_valuation_subring ↔ algebraMap P.K _ d ∈ O := fun d => ValuationSubring.mem_comap
    have prod_monic : ∀ q : ℚ, (q : P.K) ∈ h_valuation_subring := fun q => by
      rw [hmem, map_ratCast]
      exact hQ q
    have hb₀ : ∀ i, P.x i / P.x b ∈ h_valuation_subring := fun i => (hmem _).2 (ha (Sum.inl i))
    have sieve_bound : (aeval (fun i => P.x i / P.x b) (P.g j))⁻¹ ∈ h_valuation_subring :=
      (hmem _).2 (ha (Sum.inr (Sum.inl ())))
    obtain ⟨l, h_remaining_15, h_last_bound, l_ne_one, linear_le_tower⟩ := unit_exists_outside_set hF h_valuation_subring prod_monic b hb₀ j hj0 sieve_bound U hU
    have key : ∀ d : P.K, d ≠ 0 → d ∈ h_valuation_subring → d⁻¹ ∈ h_valuation_subring → 1 ≤ O.valuation (algebraMap P.K _ d) := by
      intro d hd h1 h2
      rw [valuation_eq_one_if_unit_in_subring O ((map_ne_zero _).2 hd) ((hmem _).1 h1)
        (by rw [← map_inv₀ (algebraMap P.K _)]; exact (hmem _).1 h2)]
    refine ⟨⟨l, h_remaining_15⟩, ?_⟩
    change 1 ≤ O.valuation (algebraMap P.K _ (if w (z.val (u l)) < 1 then u l else (u l)⁻¹))
    split_ifs
    · exact key _ h_last_bound l_ne_one linear_le_tower
    · exact key _ (inv_ne_zero h_last_bound) linear_le_tower (by rwa [inv_inv])
  have ha : ∀ i, w.1 (z.val (a i)) ≤ 1 := by
    rintro (i | _ | l | l)
    · change w (z.val (P.x i / P.x b)) ≤ 1
      by_cases hxb : P.x b = 0
      · simp [hxb, val_zero_eq_zero_valuation_approximation_bounds_3_3]
      · obtain ⟨hinv, -⟩ := val_inv_of_coefficients z hG hz (log_height_upper_bound_height_bounds_and_monotonicity.coord b).1 (log_height_upper_bound_height_bounds_and_monotonicity.coord b).2 hxb
        rw [div_eq_mul_inv, val_mul_of_coefficients z hG hz (log_height_upper_bound_height_bounds_and_monotonicity.coord i).1 (log_height_upper_bound_height_bounds_and_monotonicity.coord b).2, hinv,
          map_mul, map_inv₀, ← div_eq_mul_inv]
        exact div_le_one_of_le₀ (hb i) (apply_nonneg w _)
    · exact hj1
    · exact (show w (z.val (u l)) = 1 from l.2).le
    · have h_last_bound : u l ≠ 0 := by
        intro h
        have h1 : w (z.val (u l)) = 1 := l.2
        rw [h, val_zero_eq_zero_valuation_approximation_bounds_3_3, map_zero] at h1
        exact zero_ne_one h1
      change w (z.val (u l)⁻¹) ≤ 1
      rw [(val_inv_of_coefficients z hG hz (log_height_upper_bound_height_bounds_and_monotonicity.unit l).1 (log_height_upper_bound_height_bounds_and_monotonicity.unit l).2 h_last_bound).1, map_inv₀,
        show w (z.val (u l)) = 1 from l.2, inv_one]
  obtain ⟨N₀, hN₀, independent_data_wit, k, hk⟩ := mem_v (alg_indep_from_pair P T hind) g₁ _ _ a c hFa hFc complex_sign_to_zmod2 F z w.1 hz ha
  rw [finite_place_unit_ball_eq_one, one_mul] at hk
  have h1 : 1 ≤ w (z.val (if w (z.val (u k)) < 1 then u k else (u k)⁻¹)) := by
    have hN1 : w.1 (N₀ : F) = 1 := hN N₀ independent_data_wit hN₀
    rw [hN1] at hk
    exact hk
  have from_membership : w (z.val (u k)) ≠ 1 := k.2
  split_ifs at h1 with hlt
  · linarith
  · have hgt : 1 < w (z.val (u k)) := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm from_membership)
    have transition_matrix_existence : u k ≠ 0 := by
      intro h
      rw [h, val_zero_eq_zero_valuation_approximation_bounds_3_3, map_zero] at hgt
      linarith
    rw [(val_inv_of_coefficients z hG hz (log_height_upper_bound_height_bounds_and_monotonicity.unit k).1 (log_height_upper_bound_height_bounds_and_monotonicity.unit k).2 transition_matrix_existence).1, map_inv₀] at h1
    exact absurd h1 (not_le.2 (inv_lt_one_of_one_lt₀ hgt))

end bounded_height_framework.height_bound_counting_lift.lift_preserves_main_bound
