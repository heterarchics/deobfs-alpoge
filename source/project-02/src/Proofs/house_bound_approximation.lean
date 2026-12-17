import Proofs.minkowski_lattice_construction
import Proofs.minkowski_lattice_existence

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField Module NumberField.InfinitePlace NumberField.mixedEmbedding Finset
open scoped nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]

private lemma house_bound_by_placewise_bound (x : F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ w : InfinitePlace F, w x ≤ B) : house x ≤ B := by
  change ‖canonicalEmbedding F x‖ ≤ B
  refine (pi_norm_le_iff_of_nonneg hB).2 fun φ => ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _

private lemma trace_as_sum_over_places (x : F) :
    ((Algebra.trace ℚ F x : ℚ) : ℝ) =
      ∑ w : InfinitePlace F, (mult w : ℝ) * (w.embedding x).re := by
  classical
  have h := congr_arg Complex.re (trace_eq_sum_embeddings (E := ℂ) (K := ℚ) (L := F) (x := x))
  rw [eq_ratCast, Complex.ratCast_re] at h
  rw [h, Complex.re_sum, ← Fintype.sum_equiv (RingHom.equivRatAlgHom F ℂ) (fun f => (f x).re)
      (fun φ => (φ x).re) fun _ => by simp [RingHom.equivRatAlgHom_apply]]
  rw [← Finset.sum_fiberwise Finset.univ InfinitePlace.mk (fun φ => (φ x).re)]
  refine Finset.sum_congr rfl fun w _ => ?_
  have key : ∀ φ ∈ ({φ | InfinitePlace.mk φ = w} : Finset (F →+* ℂ)),
      (φ x).re = (w.embedding x).re := by
    intro φ hφ
    rw [← (Finset.mem_filter.mp hφ).2]
    rcases embedding_mk_eq φ with h | h <;> rw [h]
    simp [NumberField.ComplexEmbedding.conjugate_coe_eq]
  rw [Finset.sum_congr rfl key, Finset.sum_const, card_filter_mk_eq, nsmul_eq_mul]

omit [NumberField F] in
private lemma real_place_embedding_is_real_algebraic_number_theory_minkowski {w : InfinitePlace F} (hw : IsReal w) (x : F) :
    (w.embedding x).im = 0 := by
  rw [← embedding_of_isReal_apply hw x, Complex.ofReal_im]


open Classical in
private def target_embedding_vector (k : Σ w : InfinitePlace F, Fin (mult w)) (v : InfinitePlace F) : ℂ :=
  if v = k.1 then (if (k.2 : ℕ) = 0 then 1 else Complex.I) else 0

private lemma trace_bound_from_approximation_algebraic_number_theory_minkowski_3 (b : (Σ w : InfinitePlace F, Fin (mult w)) → F) {G : ℝ} (hG : 0 < G)
    (h_sum_bound_4 : ∀ v : InfinitePlace F,
      ∑ k, ‖v.embedding (b k) - G * target_embedding_vector k v‖ ≤ 3 / 4 * G) (x : F) :
    G / 4 * ∑ w : InfinitePlace F, (mult w : ℝ) * w x ≤
      ∑ k, |((Algebra.trace ℚ F (x * b k) : ℚ) : ℝ)| := by
  set S := ∑ w : InfinitePlace F, (mult w : ℝ) * w x with h_s_def_3
  set M : (Σ w : InfinitePlace F, Fin (mult w)) → ℝ :=
    fun k => (mult k.1 : ℝ) * (k.1.embedding x * target_embedding_vector k k.1).re with matrix_def_proof
  set R : (Σ w : InfinitePlace F, Fin (mult w)) → ℝ := fun k => ∑ v, (mult v : ℝ) *
    (v.embedding x * (v.embedding (b k) - G * target_embedding_vector k v)).re with r_def
  have pred_trace : ∀ k, ((Algebra.trace ℚ F (x * b k) : ℚ) : ℝ) = G * M k + R k := by
    intro k
    rw [trace_as_sum_over_places]
    have h_comap_aeval : G * M k = ∑ v, (mult v : ℝ) * (v.embedding x * (G * target_embedding_vector k v)).re := by
      rw [Finset.sum_eq_single k.1]
      · simp only [matrix_def_proof]
        rw [mul_left_comm _ (G : ℂ), Complex.re_ofReal_mul]; ring
      · intro v _ frame_derivative_formula; simp [target_embedding_vector, frame_derivative_formula]
      · simp
    rw [h_comap_aeval, r_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_mul, show v.embedding x * v.embedding (b k) = v.embedding x * (G * target_embedding_vector k v) +
      v.embedding x * (v.embedding (b k) - G * target_embedding_vector k v) by ring, Complex.add_re]
    ring
  have log_bound_2 : S ≤ ∑ k, |M k| := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_le_sum fun w _ => ?_
    have hM : ∀ t : Fin (mult w), |M ⟨w, t⟩| = (fun n : ℕ => |(mult w : ℝ) *
        (w.embedding x * (if n = 0 then 1 else Complex.I)).re|) t := fun t => by
      simp only [matrix_def_proof, target_embedding_vector, ite_true]
    rw [Finset.sum_congr rfl fun t _ => hM t, Fin.sum_univ_eq_sum_range (fun n : ℕ =>
        |(mult w : ℝ) * (w.embedding x * (if n = 0 then 1 else Complex.I)).re|) (mult w),
      ← norm_embedding_eq]
    by_cases hw : IsReal w
    · have hm : mult w = 1 := mult_isReal ⟨w, hw⟩
      rw [hm]
      simp only [Finset.range_one, Finset.sum_singleton, ↓reduceIte, mul_one, Nat.cast_one,
        one_mul]
      exact le_of_eq (Complex.abs_re_eq_norm.2 (real_place_embedding_is_real_algebraic_number_theory_minkowski hw x)).symm
    · have hm : mult w = 2 := mult_isComplex ⟨w, not_isReal_iff_isComplex.mp hw⟩
      rw [hm]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, ↓reduceIte, mul_one,
        one_ne_zero, zero_add, Complex.mul_I_re, Nat.cast_ofNat, abs_mul, abs_neg]
      have := Complex.norm_le_abs_re_add_abs_im (w.embedding x)
      norm_num
      linarith
  have hR : ∀ k, |R k| ≤ ∑ v, (mult v : ℝ) * (v x * ‖v.embedding (b k) - G * target_embedding_vector k v‖) := by
    intro k
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
    rw [abs_mul, Nat.abs_cast, ← norm_embedding_eq v x, ← norm_mul]
    exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (Nat.cast_nonneg _)
  have h_sum_bound_12 : ∑ k, |R k| ≤ 3 / 4 * G * S := by
    refine (Finset.sum_le_sum fun k _ => hR k).trans ?_
    rw [Finset.sum_comm, h_s_def_3, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    simp_rw [← mul_assoc, ← Finset.mul_sum]
    have h0 : (0 : ℝ) ≤ (mult v : ℝ) * v x := by positivity
    calc (mult v : ℝ) * v x * ∑ k, ‖v.embedding (b k) - G * target_embedding_vector k v‖
        ≤ (mult v : ℝ) * v x * (3 / 4 * G) := mul_le_mul_of_nonneg_left (h_sum_bound_4 v) h0
      _ = 3 / 4 * G * (mult v : ℝ) * v x := by ring
  have hk : ∀ k, G * |M k| - |R k| ≤ |((Algebra.trace ℚ F (x * b k) : ℚ) : ℝ)| := by
    intro k
    rw [pred_trace, ← abs_of_pos hG, ← abs_mul, abs_of_pos hG]
    have := abs_sub (G * M k + R k) (R k)
    rw [add_sub_cancel_right] at this
    linarith
  calc G / 4 * S = G * S - 3 / 4 * G * S := by ring
    _ ≤ G * ∑ k, |M k| - ∑ k, |R k| := by
        have := mul_le_mul_of_nonneg_left log_bound_2 hG.le
        linarith
    _ = ∑ k, (G * |M k| - |R k|) := by rw [Finset.sum_sub_distrib, Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun k _ => hk k


private lemma house_le_place_sum (x : F) : house x ≤ ∑ w : InfinitePlace F, (mult w : ℝ) * w x :=
  house_bound_by_placewise_bound x (Finset.sum_nonneg fun w _ => by positivity) fun w =>
    calc w x ≤ (mult w : ℝ) * w x := le_mul_of_one_le_left (apply_nonneg w x) one_le_mult
      _ ≤ _ := Finset.single_le_sum (f := fun w => (mult w : ℝ) * w x)
          (fun w _ => by positivity) (Finset.mem_univ w)

private lemma house_bound_implies_condition (b : (Σ w : InfinitePlace F, Fin (mult w)) → 𝓞 F) {G : ℝ}
    (hG : 0 < G) (h_coeff_bound_2 : ∀ k, house ((b k : 𝓞 F) : F) ≤ 2 * G)
    (h_sum_bound_4 : ∀ v : InfinitePlace F,
      ∑ k, ‖v.embedding (b k : F) - G * target_embedding_vector k v‖ ≤ 3 / 4 * G)
    (κ : Fin (finrank ℚ F) ≃ (Σ w : InfinitePlace F, Fin (mult w))) :
    bounded_dual_basis_condition (fun i => b (κ i)) G := by
  refine ⟨fun i => h_coeff_bound_2 _, ?_⟩
  have ideal_restriction_norm_bound := trace_bound_from_approximation_algebraic_number_theory_minkowski_3 (fun k => (b k : F)) hG h_sum_bound_4
  let Φ : F →ₗ[ℚ] (Fin (finrank ℚ F) → ℚ) :=
    { toFun := fun x i => Algebra.trace ℚ F (x * b (κ i))
      map_add' := fun x y => by ext i; simp [add_mul]
      map_smul' := fun c x => by ext i; simp }
  have hsum : ∀ x : F, ∑ k, |((Algebra.trace ℚ F (x * b k) : ℚ) : ℝ)| =
      ∑ i, |((Φ x i : ℚ) : ℝ)| := fun x =>
    (Fintype.sum_equiv κ _ _ fun i => rfl).symm
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h0 := ideal_restriction_norm_bound x
    rw [hsum, hx] at h0
    simp only [Pi.zero_apply, Rat.cast_zero, abs_zero, Finset.sum_const_zero] at h0
    have hS : ∑ w : InfinitePlace F, (mult w : ℝ) * w x ≤ 0 := by
      by_contra hneg
      have : 0 < G / 4 * ∑ w : InfinitePlace F, (mult w : ℝ) * w x := by
        have := not_le.1 hneg; positivity
      linarith
    obtain ⟨φ⟩ := (inferInstance : Nonempty (F →+* ℂ))
    have hw : InfinitePlace.mk φ x ≤ 0 :=
      (le_mul_of_one_le_left (apply_nonneg _ x) one_le_mult).trans
        ((Finset.single_le_sum (f := fun w => (mult w : ℝ) * w x) (fun w _ => by positivity)
          (Finset.mem_univ (InfinitePlace.mk φ))).trans hS)
    rw [InfinitePlace.apply] at hw
    exact (map_eq_zero φ).1 (norm_le_zero_iff.1 hw)
  have hdim : finrank ℚ F = finrank ℚ (Fin (finrank ℚ F) → ℚ) := by simp
  let e := LinearMap.linearEquivOfInjective Φ hinj hdim
  have he : ∀ y, Φ (e.symm y) = y := fun y => e.apply_symm_apply y
  refine ⟨fun i => e.symm (Pi.single i 1), fun i j => ?_, fun i => ?_⟩
  · have := congr_fun (he (Pi.single i 1)) j
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk] at this
    rw [this, Pi.single_apply]
    simp [eq_comm]
  · have h := ideal_restriction_norm_bound (e.symm (Pi.single i 1))
    rw [hsum, he] at h
    have h1 : ∑ j, |(((Pi.single i (1 : ℚ) : Fin (finrank ℚ F) → ℚ) j : ℚ) : ℝ)| = 1 := by
      simp only [Pi.single_apply, apply_ite (fun q : ℚ => |(q : ℝ)|), Rat.cast_one, abs_one,
        Rat.cast_zero, abs_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [h1] at h
    calc house (e.symm (Pi.single i 1)) * G ≤
        (∑ w : InfinitePlace F, (mult w : ℝ) * w (e.symm (Pi.single i 1))) * G :=
          mul_le_mul_of_nonneg_right (house_le_place_sum _) hG.le
      _ ≤ 4 := by nlinarith


private lemma exists_integral_element_approximating (Δ : 𝓞 F) (hΔ : Δ ≠ 0) (τ : InfinitePlace F → ℂ)
    (hτ : ∀ w, IsReal w → (τ w).im = 0) :
    ∃ a : 𝓞 F, Δ ∣ a ∧ ∀ w : InfinitePlace F,
      ‖w.embedding (a : F) - τ w‖ ≤ approximation_constant F * house (Δ : F) := by
  have h_alg_map_apply : (Δ : F) ≠ 0 := by exact_mod_cast hΔ
  have hh : 0 < house (Δ : F) :=
    lt_of_lt_of_le one_pos (one_le_house_of_isIntegral (RingOfIntegers.isIntegral_coe Δ) h_alg_map_apply)
  have hI : FractionalIdeal.spanSingleton (𝓞 F)⁰ (Δ : F) ≠ 0 :=
    fun h => h_alg_map_apply (FractionalIdeal.spanSingleton_eq_zero_iff.mp h)
  have hnorm : ((FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 F)⁰ (Δ : F)) : ℚ) : ℝ) ≤
      ∏ w : InfinitePlace F, (fun _ => house (Δ : F)) w ^ w.mult := by
    rw [FractionalIdeal.absNorm_span_singleton, ← prod_eq_abs_norm]
    gcongr with w
    rw [← norm_embedding_eq]
    exact norm_embedding_le_house _ _
  obtain ⟨u, hu, h_approx_bound_7⟩ := main_result_approximation_property F _ (fun _ => house (Δ : F)) hI (fun _ => hh) hnorm
    (((fun w => (τ w.1).re), fun w => τ w.1) : mixedSpace F)
  obtain ⟨z, rfl⟩ := (FractionalIdeal.mem_spanSingleton (𝓞 F)⁰).1 hu
  have e : z • (Δ : F) = ((z * Δ : 𝓞 F) : F) := by
    rw [Algebra.smul_def]; push_cast; rfl
  refine ⟨z * Δ, dvd_mul_left Δ z, fun w => ?_⟩
  have h := h_approx_bound_7 w
  rw [e] at h
  by_cases hw : IsReal w
  · rw [normAtPlace_apply_of_isReal hw] at h
    have e1 : τ w = ((τ w).re : ℂ) := Complex.ext (by simp) (by simp [hτ w hw])
    rw [e1, ← embedding_of_isReal_apply hw, ← Complex.ofReal_sub, Complex.norm_real,
      norm_sub_rev]
    simpa [mixedEmbedding_apply_isReal] using h
  · have hc := not_isReal_iff_isComplex.mp hw
    rw [normAtPlace_apply_of_isComplex hc] at h
    rw [norm_sub_rev]
    simpa [mixedEmbedding_apply_isComplex] using h

theorem bounded_divisor_existence_algebraic_number_theory_minkowski_2 : bounded_divisor_existence_algebraic_number_theory_minkowski_3 := by
  intro F _ _ Δ G hΔ hG
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have h_alg_map_apply : (Δ : F) ≠ 0 := by exact_mod_cast hΔ
  have hh : 1 ≤ house (Δ : F) :=
    one_le_house_of_isIntegral (RingOfIntegers.isIntegral_coe Δ) h_alg_map_apply
  have hμ : 0 < approximation_constant F := by unfold approximation_constant; positivity
  set ε := approximation_constant F * house (Δ : F) with set_eps
  have hε0 : 0 < ε := by positivity
  have hε : 16 * finrank ℚ F * ε ≤ G := by rw [set_eps, ← mul_assoc]; exact hG
  have h_min_spec : 0 < G := lt_of_lt_of_le (by positivity) hε
  have hex : ∀ k : (Σ w : InfinitePlace F, Fin (mult w)), ∃ a : 𝓞 F, Δ ∣ a ∧
      ∀ v : InfinitePlace F, ‖v.embedding (a : F) - (G : ℂ) * target_embedding_vector k v‖ ≤ ε := by
    intro k
    refine exists_integral_element_approximating Δ hΔ (fun v => (G : ℂ) * target_embedding_vector k v) fun w hw => ?_
    unfold target_embedding_vector
    split_ifs with h1 h2
    · simp
    · exfalso
      have hm : mult k.1 = 1 := by rw [← h1]; exact mult_isReal ⟨w, hw⟩
      have hk := k.2.isLt
      omega
    · simp
  choose b hb box_extension_bound using hex
  have hcard : Fintype.card (Σ w : InfinitePlace F, Fin (mult w)) = finrank ℚ F := by
    simp [Fintype.card_sigma, sum_mult_eq]
  let κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun i => b (κ i), house_bound_implies_condition b h_min_spec (fun k => ?_) (fun v => ?_) κ, fun i => hb _⟩
  · refine house_bound_by_placewise_bound _ (by positivity) fun v => ?_
    rw [← norm_embedding_eq]
    have h1 := box_extension_bound k v
    have h2 : ‖target_embedding_vector k v‖ ≤ 1 := by unfold target_embedding_vector; split_ifs <;> simp
    have h3 := norm_sub_norm_le (v.embedding (b k : F)) ((G : ℂ) * target_embedding_vector k v)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h_min_spec.le] at h3
    have h4 : ε ≤ G := by nlinarith
    nlinarith
  · calc ∑ k, ‖v.embedding (b k : F) - (G : ℂ) * target_embedding_vector k v‖
        ≤ ∑ _k : (Σ w : InfinitePlace F, Fin (mult w)), ε := Finset.sum_le_sum fun k _ => box_extension_bound k v
      _ = finrank ℚ F * ε := by rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
      _ ≤ 3 / 4 * G := by nlinarith

end bounded_height_framework.algebraic_number_theory_minkowski
