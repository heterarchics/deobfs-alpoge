import Proofs.integral_trace_approximation
import Proofs.integrality_house_bound
import Proofs.house_bound_finiteness

namespace bounded_height_framework.algebraic_number_theory_minkowski

open Matrix

theorem real_row_space_decomposition_algebraic_number_theory_minkowski_2 : real_row_space_decomposition_algebraic_number_theory_minkowski_3 := by
  classical
  intro d N M z hz
  let A : Matrix (Fin d) (Fin N) ℝ := M.map (Int.cast)
  let f : (Fin N → ℝ) →ₗ[ℝ] (Fin d → ℝ) := A.mulVecLin
  let φ : Module.Dual ℝ (Fin N → ℝ) := ∑ j, z j • LinearMap.proj j
  have h_phi_eval_eq : ∀ x, φ x = ∑ j, z j * x j := by
    intro x
    simp [φ]
  have hφ : φ ∈ (LinearMap.ker f).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro x hx
    rw [h_phi_eval_eq]
    refine hz x fun i => ?_
    have h := congrFun (LinearMap.mem_ker.1 hx) i
    simpa [f, A, Matrix.mulVec, dotProduct] using h
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hφ
  obtain ⟨ψ, hψ⟩ := hφ
  refine ⟨fun i => ψ (Pi.single i 1), fun j => ?_⟩
  have h := LinearMap.congr_fun hψ (Pi.single j 1)
  have h1 : φ (Pi.single j 1) = z j := by
    rw [h_phi_eval_eq]
    simp [Pi.single_apply]
  have h2 : f (Pi.single j 1) = ∑ i, (M i j : ℝ) • (Pi.single i 1 : Fin d → ℝ) := by
    ext i
    simp [f, A, Matrix.mulVec, dotProduct, Pi.single_apply, Finset.sum_apply]
  rw [← h1, ← h, LinearMap.dualMap_apply, h2, map_sum]
  simp [mul_comm]

end bounded_height_framework.algebraic_number_theory_minkowski

namespace bounded_height_framework.algebraic_number_theory_minkowski

theorem integer_approximation_from_rational_algebraic_number_theory_minkowski_2 : integer_approximation_for_kernels :=
  combined_kernel_implies_integer_approximation integer_kernel_basis_exists_algebraic_number_theory_minkowski_2 rational_functional_integer_representative_algebraic_number_theory_minkowski_2
    real_row_space_decomposition_algebraic_number_theory_minkowski_2

end bounded_height_framework.algebraic_number_theory_minkowski

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField Module

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
private lemma evaluation_sub_additive {r : ℕ} (s : Fin r → 𝓞 F) (a b : Finset (Fin r) → ℤ) :
    tensor_table_evaluate s (a - b) = tensor_table_evaluate s a - tensor_table_evaluate s b := by
  simp only [tensor_table_evaluate, Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]

private lemma evaluation_empty_set_product {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) (J : Finset (Fin r)) :
    subset_product_x s ∅ J = ∏ i ∈ J, s i := by
  simp [subset_product_x]

private lemma two_pow_n_le_exp_n_algebraic_number_theory_minkowski (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) n

private def pushforward_coefficients {r r' : ℕ} (e : Fin r ↪ Fin r') (v : Fin r → ℤ) (c : Finset (Fin r) → ℤ) :
    Finset (Fin r') → ℤ :=
  fun L => ∑ J, ∑ K ∈ J.powerset, if K.map e = L then c J * ∏ i ∈ J \ K, (-v i) else 0

omit [NumberField F] in
private lemma pushforward_preserves_evaluation {r r' : ℕ} (s : Fin r → 𝓞 F) (s' : Fin r' → 𝓞 F) (e : Fin r ↪ Fin r')
    (v : Fin r → ℤ) (hs : ∀ i, s' (e i) = s i + v i) (c : Finset (Fin r) → ℤ) :
    tensor_table_evaluate s' (pushforward_coefficients e v c) = tensor_table_evaluate s c := by
  have key : ∀ J : Finset (Fin r), ∏ i ∈ J, s i =
      ∑ K ∈ J.powerset, (∏ i ∈ K, s' (e i)) * ∏ i ∈ J \ K, ((-v i : ℤ) : 𝓞 F) := by
    intro J
    rw [← Finset.prod_add]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hs]
    push_cast
    ring
  simp only [tensor_table_evaluate, evaluation_empty_set_product, pushforward_coefficients, key, Finset.mul_sum, Int.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun K _ => ?_
  simp only [apply_ite (Int.cast : ℤ → 𝓞 F), Int.cast_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Finset.prod_map]
  push_cast
  ring

private lemma pushforward_coefficient_bound {r r' : ℕ} (e : Fin r ↪ Fin r') (v : Fin r → ℤ)
    (c : Finset (Fin r) → ℤ) (ℓ M : ℝ) (hℓ : 0 ≤ ℓ) (boolean_component_weight : ∀ i, |(v i : ℝ)| ≤ Real.exp ℓ)
    (hc : ∀ J, |(c J : ℝ)| ≤ M) (L : Finset (Fin r')) :
    |(pushforward_coefficients e v c L : ℝ)| ≤ 2 ^ r * (2 ^ r * (M * Real.exp (ℓ * r))) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hc ∅)
  have log_height_bound : ∀ J K, |((if K.map e = L then c J * ∏ i ∈ J \ K, (-v i) else 0 : ℤ) : ℝ)| ≤
      M * Real.exp (ℓ * r) := by
    intro J K
    split_ifs
    · push_cast
      rw [abs_mul, Finset.abs_prod]
      refine mul_le_mul (hc J) ?_ (Finset.prod_nonneg fun _ _ => abs_nonneg _) hM
      calc ∏ i ∈ J \ K, |-(v i : ℝ)| ≤ ∏ _i ∈ J \ K, Real.exp ℓ :=
            Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => by rw [abs_neg]; exact boolean_component_weight i
        _ = Real.exp ℓ ^ (J \ K).card := Finset.prod_const _
        _ ≤ Real.exp ℓ ^ r := by
            refine pow_le_pow_right₀ (Real.one_le_exp hℓ) ?_
            simpa using Finset.card_le_univ (J \ K)
        _ = Real.exp (ℓ * r) := by rw [← Real.exp_nat_mul, mul_comm]
    · simp only [Int.cast_zero, abs_zero]
      exact mul_nonneg hM (Real.exp_pos _).le
  have hinner : ∀ J : Finset (Fin r), ∑ K ∈ J.powerset,
      |((if K.map e = L then c J * ∏ i ∈ J \ K, (-v i) else 0 : ℤ) : ℝ)| ≤
      2 ^ r * (M * Real.exp (ℓ * r)) := by
    intro J
    refine (Finset.sum_le_card_nsmul _ _ _ fun K _ => log_height_bound J K).trans ?_
    rw [Finset.card_powerset, nsmul_eq_mul]
    push_cast
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hM (Real.exp_pos _).le)
    exact pow_le_pow_right₀ (by norm_num) (by simpa using Finset.card_le_univ J)
  unfold pushforward_coefficients
  push_cast
  calc _ ≤ ∑ J, |∑ K ∈ J.powerset,
        ((if K.map e = L then c J * ∏ i ∈ J \ K, (-v i) else 0 : ℤ) : ℝ)| := by
        push_cast
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ J : Finset (Fin r), 2 ^ r * (M * Real.exp (ℓ * r)) :=
        Finset.sum_le_sum fun J _ => (Finset.abs_sum_le_sum_abs _ _).trans (hinner J)
    _ = 2 ^ r * (2 ^ r * (M * Real.exp (ℓ * r))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

private lemma lift_congruence_invariance {r r' : ℕ} (s : Fin r → 𝓞 F) (s' : Fin r' → 𝓞 F) (e : Fin r ↪ Fin r')
    (v : Fin r → ℤ) (Λ ℓ : ℝ) (h_aeval_eq_zero : bounded_lift_and_approximation s Λ) (hs : ∀ i, s' (e i) = s i + v i)
    (hℓ : 1 ≤ ℓ) (hΛ : ℓ * r' ≤ Λ) (boolean_component_weight : ∀ i, |(v i : ℝ)| ≤ Real.exp ℓ) (x : 𝓞 F) :
    ∃ c, tensor_table_evaluate s' c = x ∧ ∀ J, |(c J : ℝ)| ≤ Real.exp (4 * Λ) * (1 + house (x : F)) := by
  obtain ⟨c, hcx, hc⟩ := h_aeval_eq_zero.lift x
  refine ⟨pushforward_coefficients e v c, by rw [pushforward_preserves_evaluation s s' e v hs, hcx], fun L => ?_⟩
  have h_r_le_r_prime : (r : ℝ) ≤ r' := by
    have := Fintype.card_le_of_embedding e
    simp only [Fintype.card_fin] at this
    exact_mod_cast this
  have hr' : (r' : ℝ) ≤ ℓ * r' := le_mul_of_one_le_left (Nat.cast_nonneg _) hℓ
  have ell_r_le_ell_r : ℓ * r ≤ ℓ * r' := mul_le_mul_of_nonneg_left h_r_le_r_prime (by linarith)
  have hx : 0 ≤ 1 + house (x : F) := by linarith [house_nonneg (x : F)]
  refine (pushforward_coefficient_bound e v c ℓ _ (by linarith) boolean_component_weight hc L).trans ?_
  have h2 := two_pow_n_le_exp_n_algebraic_number_theory_minkowski r
  have hE : Real.exp r * (Real.exp r * (Real.exp Λ * Real.exp (ℓ * r))) ≤ Real.exp (4 * Λ) := by
    simp only [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  calc (2 : ℝ) ^ r * (2 ^ r * (Real.exp Λ * (1 + house (x : F)) * Real.exp (ℓ * r)))
      = 2 ^ r * (2 ^ r * (Real.exp Λ * Real.exp (ℓ * r))) * (1 + house (x : F)) := by ring
    _ ≤ Real.exp r * (Real.exp r * (Real.exp Λ * Real.exp (ℓ * r))) * (1 + house (x : F)) := by
        gcongr
    _ ≤ Real.exp (4 * Λ) * (1 + house (x : F)) := mul_le_mul_of_nonneg_right hE hx

theorem frame_extension_statement_algebraic_number_theory_minkowski_3 : height_bound_embedding_shift := by
  intro F _ _ r r' s s' e v Λ ℓ h_aeval_eq_zero hs hℓ hΛ boolean_component_weight hs'
  have hr' : (r' : ℝ) ≤ ℓ * r' := le_mul_of_one_le_left (Nat.cast_nonneg _) hℓ
  have h_norm_nonzero : 0 ≤ Λ := by linarith [(Nat.cast_nonneg r' : (0 : ℝ) ≤ r')]
  have hlift := lift_congruence_invariance s s' e v Λ ℓ h_aeval_eq_zero hs hℓ hΛ boolean_component_weight
  refine ⟨fun x => ?_, fun x hx => ?_⟩
  · obtain ⟨c, hcx, hc⟩ := hlift x
    refine ⟨c, hcx, fun J => (hc J).trans ?_⟩
    have hx : 0 ≤ 1 + house (x : F) := by linarith [house_nonneg (x : F)]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hx
  · set n : Finset (Fin r') → ℤ := fun J => round (x J)
    have h_approx_bound_11 : ∀ J, |x J - n J| ≤ 1 / 2 := fun J => abs_sub_round (x J)
    have hy : house ((tensor_table_evaluate s' n : 𝓞 F) : F) ≤ Real.exp (2 * Λ) := by
      rw [house, canonicalEmbedding.norm_le_iff]
      intro φ
      have complex_sign_to_zmod2 : φ ((tensor_table_evaluate s' n : 𝓞 F) : F) =
          ∑ J, (((n J : ℝ) - x J : ℝ) : ℂ) * ∏ i ∈ J, φ (s' i : F) := by
        have h0 := hx φ
        simp only [evaluation_empty_set_product] at h0
        simp only [tensor_table_evaluate, evaluation_empty_set_product, map_sum, map_mul, map_intCast, map_prod,
          RingOfIntegers.coe_eq_algebraMap] at *
        push_cast
        simp only [sub_mul, Finset.sum_sub_distrib, h0, sub_zero]
      rw [complex_sign_to_zmod2]
      calc ‖∑ J, (((n J : ℝ) - x J : ℝ) : ℂ) * ∏ i ∈ J, φ (s' i : F)‖
          ≤ ∑ J : Finset (Fin r'), ‖(((n J : ℝ) - x J : ℝ) : ℂ) * ∏ i ∈ J, φ (s' i : F)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _J : Finset (Fin r'), Real.exp (ℓ * r') := by
            refine Finset.sum_le_sum fun J _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_prod]
            have h1 : |(n J : ℝ) - x J| ≤ 1 := by
              rw [abs_sub_comm]; linarith [h_approx_bound_11 J]
            have h2 : ∏ i ∈ J, ‖φ (s' i : F)‖ ≤ Real.exp (ℓ * r') := by
              calc ∏ i ∈ J, ‖φ (s' i : F)‖ ≤ ∏ _i ∈ J, Real.exp ℓ :=
                    Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
                      fun i _ => (norm_embedding_le_house _ φ).trans (hs' i)
                _ = Real.exp ℓ ^ J.card := Finset.prod_const _
                _ ≤ Real.exp ℓ ^ r' := by
                    refine pow_le_pow_right₀ (Real.one_le_exp (by linarith)) ?_
                    simpa using Finset.card_le_univ J
                _ = Real.exp (ℓ * r') := by rw [← Real.exp_nat_mul, mul_comm]
            calc |(n J : ℝ) - x J| * ∏ i ∈ J, ‖φ (s' i : F)‖ ≤ 1 * Real.exp (ℓ * r') :=
                  mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _) zero_le_one
              _ = Real.exp (ℓ * r') := one_mul _
        _ = 2 ^ r' * Real.exp (ℓ * r') := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
              nsmul_eq_mul]
            push_cast
            ring
        _ ≤ Real.exp r' * Real.exp (ℓ * r') :=
            mul_le_mul_of_nonneg_right (two_pow_n_le_exp_n_algebraic_number_theory_minkowski r') (Real.exp_pos _).le
        _ ≤ Real.exp (2 * Λ) := by
            rw [← Real.exp_add]
            exact Real.exp_le_exp.mpr (by linarith)
    obtain ⟨c', hlift_coefficient, hc'⟩ := hlift (tensor_table_evaluate s' n)
    refine ⟨n - c', by rw [evaluation_sub_additive, hlift_coefficient, sub_self], fun J => ?_⟩
    have hb := hc' J
    have hh : 1 + house ((tensor_table_evaluate s' n : 𝓞 F) : F) ≤ 1 + Real.exp (2 * Λ) := by linarith
    have h4 : Real.exp (4 * Λ) * (1 + Real.exp (2 * Λ)) ≤ 2 * Real.exp (6 * Λ) := by
      rw [mul_add, mul_one, ← Real.exp_add, show 4 * Λ + 2 * Λ = 6 * Λ by ring]
      have : Real.exp (4 * Λ) ≤ Real.exp (6 * Λ) := Real.exp_le_exp.mpr (by linarith)
      linarith
    have reduction_coordinate_height_dichotomy : 1 ≤ Real.exp (6 * Λ) := Real.one_le_exp (by linarith)
    have eval_sum_result : 3 * Real.exp (6 * Λ) ≤ Real.exp (10 * Λ + 5) := by
      have : Real.exp (10 * Λ + 5) = Real.exp (6 * Λ) * Real.exp (4 * Λ + 5) := by
        rw [← Real.exp_add]; ring_nf
      rw [this]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le |>.trans_eq' (mul_comm _ _)
      linarith [Real.add_one_le_exp (4 * Λ + 5)]
    have hmul : |(c' J : ℝ)| ≤ Real.exp (4 * Λ) * (1 + Real.exp (2 * Λ)) :=
      hb.trans (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le)
    calc |x J - ((n - c') J : ℤ)| = |(x J - n J) + c' J| := by
          congr 1; simp only [Pi.sub_apply, Int.cast_sub]; ring
      _ ≤ |x J - n J| + |(c' J : ℝ)| := abs_add_le _ _
      _ ≤ Real.exp (10 * Λ + 5) := by linarith [h_approx_bound_11 J]

end bounded_height_framework.algebraic_number_theory_minkowski

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField Module

variable {F : Type} [Field F] [NumberField F]

private lemma trace_abs_le_degree_house (β : F) :
    |((Algebra.trace ℚ F β : ℚ) : ℝ)| ≤ finrank ℚ F * house β := by
  have h := trace_eq_sum_embeddings (K := ℚ) (L := F) (E := ℂ) (x := β)
  rw [← Complex.norm_ratCast, ← eq_ratCast (algebraMap ℚ ℂ), h]
  calc ‖∑ σ : F →ₐ[ℚ] ℂ, σ β‖ ≤ ∑ σ : F →ₐ[ℚ] ℂ, ‖σ β‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : F →ₐ[ℚ] ℂ, house β :=
        Finset.sum_le_sum fun σ _ ↦ norm_embedding_le_house β σ.toRingHom
    _ = finrank ℚ F * house β := by
        rw [Finset.sum_const, Finset.card_univ, AlgHom.card, nsmul_eq_mul]

private lemma dual_basis_expansion_algebraic_number_theory_minkowski {ι : Type} [Fintype ι] [DecidableEq ι] (b b' : ι → F)
    (hcard : Fintype.card ι = finrank ℚ F)
    (h_matrix_identity_2 : ∀ i j, Algebra.trace ℚ F (b' i * b j) = if i = j then 1 else 0) (x : F) :
    x = ∑ i, (Algebra.trace ℚ F (b' i * x) : F) * b i := by
  have hli : LinearIndependent ℚ b := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h := congrArg (fun y ↦ Algebra.trace ℚ F (b' i * y)) hg
    simp only [Finset.mul_sum, map_sum, mul_zero, map_zero, mul_smul_comm, map_smul, h_matrix_identity_2,
      smul_eq_mul, mul_ite, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
    exact h
  have : Nonempty ι := Fintype.card_pos_iff.mp (hcard ▸ Module.finrank_pos)
  let B := basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hB : ∀ i, B i = b i := fun i ↦ by
    simp [B]
  have hypothesis_name : ∀ k, Algebra.trace ℚ F (b' k * x) = B.repr x k := by
    intro k
    conv_lhs => rw [← B.sum_repr x]
    simp only [hB, Finset.mul_sum, map_sum, mul_smul_comm, map_smul, h_matrix_identity_2, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  conv_lhs => rw [← B.sum_repr x]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hypothesis_name, hB, Rat.smul_def]

omit [NumberField F] in
private lemma elementary_sym_embedding_compat {r : ℕ} (φ : F →+* ℂ) (s : Fin r → 𝓞 F) (J : Finset (Fin r)) :
    subset_product_x (fun i ↦ φ (s i : F)) ∅ J = φ ((subset_product_x s ∅ J : 𝓞 F) : F) := by
  simp [subset_product_x, map_prod]

private lemma ring_hom_commutes_with_algebraic_number_theory_minkowski_3 {r : ℕ} (φ : F →+* ℂ) (s : Fin r → 𝓞 F) (c : Finset (Fin r) → ℤ) :
    φ ((tensor_table_evaluate s c : 𝓞 F) : F) = ∑ J, (c J : ℂ) * φ ((subset_product_x s ∅ J : 𝓞 F) : F) := by
  simp [tensor_table_evaluate, map_sum, map_mul, map_intCast]

theorem frame_surjectivity_statement_holds : element_preimage_height_bound := by
  intro F _ _ r s ℓ Λ hP x
  obtain ⟨c, G, hG, ⟨hb, b', h_matrix_identity_2, hb'⟩, hw⟩ := hP.frame
  obtain ⟨hℓ, ell_r_le_ell_r, -⟩ := hP.size
  let q : Fin (finrank ℚ F) → ℚ := fun i ↦ Algebra.trace ℚ F (b' i * (x : F))
  let X : Finset (Fin r) → ℝ := fun J ↦ ∑ i, (q i : ℝ) * (c i J : ℝ)
  have hx : (x : F) = ∑ i, (q i : F) * ((tensor_table_evaluate s (c i) : 𝓞 F) : F) :=
    dual_basis_expansion_algebraic_number_theory_minkowski (fun i ↦ ((tensor_table_evaluate s (c i) : 𝓞 F) : F)) b' (Fintype.card_fin _) h_matrix_identity_2 x
  obtain ⟨c0, hc0, -⟩ := hP.jacobian_like_matrix.lift x
  have hrel : ∀ φ : F →+* ℂ, ∑ J, (((X J - c0 J : ℝ)) : ℂ) * subset_product_x (fun i ↦ φ (s i : F)) ∅ J
      = 0 := by
    intro φ
    have h0 : φ (x : F) = ∑ J, (c0 J : ℂ) * φ ((subset_product_x s ∅ J : 𝓞 F) : F) := by
      rw [← hc0, ring_hom_commutes_with_algebraic_number_theory_minkowski_3]
    have h1 : φ (x : F) =
        ∑ J, (∑ i, (q i : ℂ) * (c i J : ℂ)) * φ ((subset_product_x s ∅ J : 𝓞 F) : F) := by
      conv_lhs => rw [hx]
      simp only [map_sum, map_mul, map_ratCast, ring_hom_commutes_with_algebraic_number_theory_minkowski_3, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun J _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    simp only [elementary_sym_embedding_compat, X, Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.ofReal_ratCast, Complex.ofReal_intCast, sub_mul, Finset.sum_sub_distrib]
    rw [← h0, ← h1, sub_self]
  obtain ⟨c1, hc1, box_extension_bound⟩ := hP.jacobian_like_matrix.of_target (fun J ↦ X J - c0 J) hrel
  refine ⟨c0 + c1, ?_, ?_⟩
  · have : tensor_table_evaluate s (c0 + c1) = tensor_table_evaluate s c0 + tensor_table_evaluate s c1 := by
      simp only [tensor_table_evaluate, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]
    rw [this, hc0, hc1, add_zero]
  have hq : ∀ i, |(q i : ℝ)| * (2 * G) ≤ 8 * finrank ℚ F * house (x : F) := by
    intro i
    have h1 : |(q i : ℝ)| ≤ finrank ℚ F * (house (b' i) * house (x : F)) :=
      (trace_abs_le_degree_house _).trans
        (mul_le_mul_of_nonneg_left (house_mul_le _ _) (Nat.cast_nonneg _))
    have hxh := house_nonneg (x : F)
    calc |(q i : ℝ)| * (2 * G) ≤ (finrank ℚ F * (house (b' i) * house (x : F))) * (2 * G) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 2 * finrank ℚ F * house (x : F) * (house (b' i) * G) := by ring
      _ ≤ 2 * finrank ℚ F * house (x : F) * 4 := mul_le_mul_of_nonneg_left (hb' i) (by positivity)
      _ = 8 * finrank ℚ F * house (x : F) := by ring
  have hX : ∀ J : Finset (Fin r),
      |X J| * Real.exp (ℓ * J.card) ≤ 8 * finrank ℚ F ^ 2 * house (x : F) := by
    intro J
    have he := (Real.exp_pos (ℓ * J.card)).le
    calc |X J| * Real.exp (ℓ * J.card)
        ≤ (∑ i, |(q i : ℝ)| * |(c i J : ℝ)|) * Real.exp (ℓ * J.card) := by
          gcongr
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          simp only [abs_mul]
      _ = ∑ i, |(q i : ℝ)| * (|(c i J : ℝ)| * Real.exp (ℓ * J.card)) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ ∑ i, |(q i : ℝ)| * (2 * G) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hw i J) (abs_nonneg _)
      _ ≤ ∑ _i : Fin (finrank ℚ F), 8 * finrank ℚ F * house (x : F) :=
          Finset.sum_le_sum fun i _ ↦ hq i
      _ = 8 * finrank ℚ F ^ 2 * house (x : F) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  intro J
  have left_kernel_of_one_minus_eps : (J.card : ℝ) ≤ r := by
    exact_mod_cast (Finset.card_le_univ J).trans (Fintype.card_fin r).le
  have exp_nilpotent_intertiner : Real.exp Λ * Real.exp (ℓ * J.card) ≤ Real.exp (2 * Λ) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left left_kernel_of_one_minus_eps hℓ])
  have hdiff : |(((c0 + c1) J : ℤ) : ℝ) - X J| ≤ Real.exp Λ := by
    have := box_extension_bound J
    rw [← abs_neg]
    convert this using 2
    simp only [Pi.add_apply, Int.cast_add]
    ring
  have he := (Real.exp_pos (ℓ * J.card)).le
  calc |(((c0 + c1) J : ℤ) : ℝ)| * Real.exp (ℓ * J.card)
      ≤ (|X J| + Real.exp Λ) * Real.exp (ℓ * J.card) := by
        gcongr
        calc |(((c0 + c1) J : ℤ) : ℝ)| = |X J + ((((c0 + c1) J : ℤ) : ℝ) - X J)| := by ring_nf
          _ ≤ |X J| + |(((c0 + c1) J : ℤ) : ℝ) - X J| := abs_add_le _ _
          _ ≤ |X J| + Real.exp Λ := by gcongr
    _ = |X J| * Real.exp (ℓ * J.card) + Real.exp Λ * Real.exp (ℓ * J.card) := by ring
    _ ≤ 8 * finrank ℚ F ^ 2 * house (x : F) + Real.exp (2 * Λ) := add_le_add (hX J) exp_nilpotent_intertiner

end bounded_height_framework.algebraic_number_theory_minkowski

end
