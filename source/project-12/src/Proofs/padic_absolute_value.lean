import Proofs.kaehler_rank_formula

noncomputable section

namespace bounded_height_framework.valuation_derivation_framework

open Classical bounded_height_framework.derivation_valuation_complex Polynomial IntermediateField Module


namespace valuation_uniqueness_convergence

def valuation_conditions_valuation_uniqueness_convergence {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F] (z η : F)
    (a ρ : PadicAlgCl p) (w : Valuation F Γ) : Prop :=
  (∀ g, valuation_int_part (w g) = 0) ∧ (∀ t : PadicAlgCl p, log_cubed_bound (w (algebraMap _ F t)) = Real.log ‖t‖) ∧
  (∀ P : (PadicAlgCl p)[X], w (aeval ((z - algebraMap _ F a) / algebraMap _ F ρ) P) =
    P.support.sup fun n => w (algebraMap _ F (P.coeff n))) ∧ w η < 1

def residue_conditions {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F] (z η : F)
    (a : PadicAlgCl p) (u : Valuation F Γ) : Prop :=
  theory_with_continuous_lub (PadicAlgCl p) u ∧ valuation_int_part (u (z - algebraMap _ F a)) = 1 ∧
    ∃ t : PadicAlgCl p, ‖t‖ < 1 ∧ u (η - algebraMap _ F t) < 1

theorem exists_rho_for_small_c {p : ℕ} [Fact p.Prime] {c : PadicAlgCl p} (hc : ‖c‖ < 1) :
    ∃ ρ : PadicAlgCl p, good_sequence_properties c 0 ρ := by
  by_cases h0 : c = 0
  · obtain ⟨ρ, h1, h2⟩ := NormedField.exists_norm_lt_one (PadicAlgCl p)
    refine ⟨ρ, Or.inr rfl, norm_pos_iff.mp h1, h2, ?_⟩
    rw [h0, norm_zero]
    exact lt_max_of_lt_right h1
  · obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq c (by norm_num : 0 < 2)
    have h1 : ‖ρ‖ ^ 2 = ‖c‖ := by rw [← norm_pow, hρ]
    have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr h0
    have h_delta_bound_4 : ρ ≠ 0 := by
      rintro rfl
      exact h0 (by rw [← hρ]; norm_num)
    have rho_pos : 0 < ‖ρ‖ := norm_pos_iff.mpr h_delta_bound_4
    refine ⟨ρ, Or.inr rfl, h_delta_bound_4, ?_, ?_⟩
    · nlinarith
    · rw [norm_zero, max_eq_right (norm_nonneg _)]
      nlinarith

namespace padic_absolute_value_extensions

def padic_alg_cl_absolute_value (p : ℕ) [Fact p.Prime] : AbsoluteValue (PadicAlgCl p) ℝ where
  toFun := fun x => ‖x‖
  map_mul' := norm_mul
  nonneg' := norm_nonneg
  eq_zero' := fun _ => norm_eq_zero
  add_le' := norm_add_le

theorem padic_alg_cl_absolute_value_eq_norm (p : ℕ) [Fact p.Prime] (x : PadicAlgCl p) :
    padic_alg_cl_absolute_value p x = ‖x‖ :=
  rfl

theorem padic_alg_cl_absolute_value_nonarchimedean (p : ℕ) [Fact p.Prime] :
    IsNonarchimedean (padic_alg_cl_absolute_value p) :=
  PadicAlgCl.isNonarchimedean p

theorem exists_gauss_absolute_value_on_polynomial_ring {p : ℕ} [Fact p.Prime] :
    ∃ v : AbsoluteValue (PadicAlgCl p)[X] ℝ, IsNonarchimedean v ∧
      ∀ P : (PadicAlgCl p)[X], (∀ n, ‖P.coeff n‖ ≤ v P) ∧ ∃ n, v P = ‖P.coeff n‖ := by
  have hna := padic_alg_cl_absolute_value_nonarchimedean p
  have hI := gaussNorm_isAbsoluteValue (v := padic_alg_cl_absolute_value p) (c := 1) hna one_pos
  refine ⟨IsAbsoluteValue.toAbsoluteValue (gaussNorm (padic_alg_cl_absolute_value p) 1), ?_, ?_⟩
  · exact isNonarchimedean_gaussNorm (padic_alg_cl_absolute_value p) hna zero_le_one
  · intro P
    refine ⟨fun n => ?_, ?_⟩
    · have h := P.le_gaussNorm (padic_alg_cl_absolute_value p) zero_le_one n
      simpa [padic_alg_cl_absolute_value_eq_norm] using h
    · obtain ⟨n, hn⟩ := P.exists_eq_gaussNorm (padic_alg_cl_absolute_value p) 1
      exact ⟨n, by simpa [padic_alg_cl_absolute_value_eq_norm] using hn⟩

theorem absolute_value_quotient_num_denom {K : Type} [Field K] (v : AbsoluteValue K[X] ℝ) {P Q : K[X]}
    (hQ : Q ≠ 0) :
    v (algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q).num /
      v (algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q).denom = v P / v Q := by
  set f := algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q with hf
  have hd := RatFunc.denom_ne_zero f
  have hQ' : algebraMap K[X] (RatFunc K) Q ≠ 0 := by
    rwa [ne_eq, map_eq_zero_iff _ (RatFunc.algebraMap_injective K)]
  have hd' : algebraMap K[X] (RatFunc K) f.denom ≠ 0 := by
    rwa [ne_eq, map_eq_zero_iff _ (RatFunc.algebraMap_injective K)]
  have h1 : algebraMap K[X] (RatFunc K) f.num / algebraMap K[X] (RatFunc K) f.denom =
      algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q := RatFunc.num_div_denom f
  rw [div_eq_div_iff hd' hQ', ← map_mul, ← map_mul] at h1
  have h2 := RatFunc.algebraMap_injective K h1
  have h3 : v f.num * v Q = v P * v f.denom := by rw [← map_mul, ← map_mul, h2]
  rw [div_eq_div_iff (v.pos hd).ne' (v.pos hQ).ne']
  exact h3


theorem extension_absolute_value_to_rational_functions {K : Type} [Field K] (v : AbsoluteValue K[X] ℝ) (boolean_component_weight : IsNonarchimedean v) :
    ∃ v' : AbsoluteValue (RatFunc K) ℝ, IsNonarchimedean v' ∧
      ∀ P : K[X], v' (algebraMap K[X] (RatFunc K) P) = v P := by
  let g : RatFunc K → ℝ := fun f => v f.num / v f.denom
  have hg : ∀ P Q : K[X], Q ≠ 0 →
      g (algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q) = v P / v Q :=
    fun P Q hQ => absolute_value_quotient_num_denom v hQ
  have hrep : ∀ x : RatFunc K, ∃ a b : K[X], b ≠ 0 ∧
      x = algebraMap K[X] (RatFunc K) a / algebraMap K[X] (RatFunc K) b :=
    fun x => ⟨x.num, x.denom, RatFunc.denom_ne_zero x, (RatFunc.num_div_denom x).symm⟩
  have kernel_nonzero_3 : ∀ b : K[X], b ≠ 0 → algebraMap K[X] (RatFunc K) b ≠ 0 := fun b hb => by
    rwa [ne_eq, map_eq_zero_iff _ (RatFunc.algebraMap_injective K)]
  have hnn : ∀ x, 0 ≤ g x := fun x => div_nonneg (v.nonneg _) (v.nonneg _)
  have hmul : ∀ x y, g (x * y) = g x * g y := by
    intro x y
    obtain ⟨a, b, hb, rfl⟩ := hrep x
    obtain ⟨c, d, hd, rfl⟩ := hrep y
    rw [div_mul_div_comm, ← map_mul (algebraMap K[X] (RatFunc K)),
      ← map_mul (algebraMap K[X] (RatFunc K)), hg _ _ (mul_ne_zero hb hd), hg _ _ hb,
      hg _ _ hd, map_mul v, map_mul v, div_mul_div_comm]
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ x, g x = 0 ↔ x = 0 := by
    intro x
    have hd := v.pos (RatFunc.denom_ne_zero x)
    change v x.num / v x.denom = 0 ↔ x = 0
    rw [div_eq_zero_iff, or_iff_left hd.ne', AbsoluteValue.eq_zero, RatFunc.num_eq_zero_iff]
  have hna : ∀ x y, g (x + y) ≤ g x ⊔ g y := by
    intro x y
    obtain ⟨a, b, hb, rfl⟩ := hrep x
    obtain ⟨c, d, hd, rfl⟩ := hrep y
    rw [div_add_div _ _ (kernel_nonzero_3 b hb) (kernel_nonzero_3 d hd), ← map_mul (algebraMap K[X] (RatFunc K)),
      ← map_mul (algebraMap K[X] (RatFunc K)), ← map_mul (algebraMap K[X] (RatFunc K)),
      ← map_add, hg _ _ (mul_ne_zero hb hd), hg _ _ hb, hg _ _ hd, map_mul v]
    have hb' := v.pos hb
    have hd' := v.pos hd
    rw [div_le_iff₀ (mul_pos hb' hd')]
    refine (boolean_component_weight _ _).trans (max_le ?_ ?_)
    · calc v (a * d) = v a / v b * (v b * v d) := by rw [map_mul v]; field_simp
        _ ≤ (v a / v b ⊔ v c / v d) * (v b * v d) :=
          mul_le_mul_of_nonneg_right le_sup_left (mul_pos hb' hd').le
    · calc v (b * c) = v c / v d * (v b * v d) := by rw [map_mul v]; field_simp
        _ ≤ (v a / v b ⊔ v c / v d) * (v b * v d) :=
          mul_le_mul_of_nonneg_right le_sup_right (mul_pos hb' hd').le
  refine ⟨{ toFun := g
            map_mul' := hmul
            nonneg' := hnn
            eq_zero' := house_zero_eq_zero_house_function_and_theta_polynomials
            add_le' := fun x y => (hna x y).trans
              (max_le (le_add_of_nonneg_right (hnn y)) (le_add_of_nonneg_left (hnn x))) },
    fun x y => hna x y, fun P => ?_⟩
  change v (algebraMap K[X] (RatFunc K) P).num / v (algebraMap K[X] (RatFunc K) P).denom = v P
  rw [RatFunc.num_algebraMap, RatFunc.denom_algebraMap, map_one v, div_one]

theorem completion_with_nonarchimedean_norm {E : Type} [Field E] (v : AbsoluteValue E ℝ) (boolean_component_weight : IsNonarchimedean v) :
    ∃ (L : Type) (_ : NormedField L) (_ : CompleteSpace L) (f : E →+* L),
      (∀ x, ‖f x‖ = v x) ∧ ∀ x y : L, ‖x + y‖ ≤ max ‖x‖ ‖y‖ := by
  refine ⟨UniformSpace.Completion (WithAbs v), inferInstance, inferInstance,
    UniformSpace.Completion.coeRingHom.comp (WithAbs.equiv v).symm.toRingHom, ?_, ?_⟩
  · intro x
    change ‖((WithAbs.toAbs v x : WithAbs v) : UniformSpace.Completion (WithAbs v))‖ = v x
    rw [UniformSpace.Completion.norm_coe]
    rfl
  · intro x y
    induction x, y using UniformSpace.Completion.induction_on₂ with
    | hp => exact isClosed_le (by fun_prop) (by fun_prop)
    | ih a b =>
      rw [← UniformSpace.Completion.coe_add, UniformSpace.Completion.norm_coe,
        UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
      exact boolean_component_weight a.ofAbs b.ofAbs

theorem transcendental_linear_combination_padic_absolute_value_extensions {p : ℕ} [Fact p.Prime] {L : Type} [NormedField L] [Algebra (PadicAlgCl p) L]
    {T : L} (hT : ∀ P : (PadicAlgCl p)[X],
      (∀ n, ‖P.coeff n‖ ≤ ‖aeval T P‖) ∧ ∃ n, ‖aeval T P‖ = ‖P.coeff n‖)
    {a ρ : PadicAlgCl p} (hρ : ρ ≠ 0) :
    Transcendental (PadicAlgCl p) (algebraMap _ L a + algebraMap _ L ρ * T) ∧
      ‖algebraMap _ L a + algebraMap _ L ρ * T‖ = max ‖a‖ ‖ρ‖ := by
  set Q : (PadicAlgCl p)[X] := C a + C ρ * X with hQ
  have pair_second_component : aeval T Q = algebraMap _ L a + algebraMap _ L ρ * T := by
    simp [hQ]
  have hc : ∀ n, Q.coeff n = if n = 0 then a else if n = 1 then ρ else 0 := by
    intro n
    rcases n with _ | _ | n <;> simp [hQ, coeff_C, coeff_X]
  refine ⟨?_, ?_⟩
  · rintro ⟨P, hP0, hP⟩
    have hcomp : aeval T (P.comp Q) = 0 := by
      rw [aeval_comp, pair_second_component]
      exact hP
    have kernel_nonzero_3 : P.comp Q ≠ 0 := by
      rw [Ne, comp_eq_zero_iff]
      rintro (h | ⟨_, h⟩)
      · exact hP0 h
      · have h1 := congrArg (fun R => R.coeff 1) h
        simp only [coeff_C, hc] at h1
        exact hρ (by simpa using h1)
    apply kernel_nonzero_3
    ext n
    have h := (hT (P.comp Q)).1 n
    rw [hcomp, norm_zero] at h
    simpa using norm_le_zero_iff.mp h
  · rw [← pair_second_component]
    obtain ⟨hle, n, hn⟩ := hT Q
    apply le_antisymm
    · rw [hn, hc n]
      split_ifs
      · exact le_max_left _ _
      · exact le_max_right _ _
      · simp
    · refine max_le ?_ ?_
      · simpa [hc] using hle 0
      · simpa [hc] using hle 1

theorem finite_sum_bound_ultrametric {L : Type} [NormedField L] (hu : ∀ x y : L, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    {ι : Type} (s : Finset ι) (f : ι → L) {r : ℝ} (hr : 0 ≤ r) (hf : ∀ i ∈ s, ‖f i‖ ≤ r) :
    ‖∑ i ∈ s, f i‖ ≤ r := by
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hu _ _).trans (max_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

theorem power_difference_bound_ultrametric {L : Type} [NormedField L]
    (hu : ∀ x y : L, ‖x + y‖ ≤ max ‖x‖ ‖y‖) {μ : ℝ} {ξ ζ : L} (hξ : ‖ξ‖ ≤ μ) (hζ : ‖ζ‖ ≤ μ)
    (n : ℕ) : ‖ξ ^ (n + 1) - ζ ^ (n + 1)‖ ≤ ‖ξ - ζ‖ * μ ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hμ : 0 ≤ μ := (norm_nonneg _).trans hξ
    have he : ξ ^ (n + 1 + 1) - ζ ^ (n + 1 + 1) =
        ξ * (ξ ^ (n + 1) - ζ ^ (n + 1)) + (ξ - ζ) * ζ ^ (n + 1) := by ring
    rw [he]
    refine (hu _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      calc ‖ξ‖ * ‖ξ ^ (n + 1) - ζ ^ (n + 1)‖ ≤ μ * (‖ξ - ζ‖ * μ ^ n) :=
            mul_le_mul hξ ih (norm_nonneg _) hμ
        _ = ‖ξ - ζ‖ * μ ^ (n + 1) := by ring
    · rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hζ _) (norm_nonneg _)

theorem fixed_point_in_unit_ball {p : ℕ} [Fact p.Prime] {L : Type} [NormedField L] [CompleteSpace L]
    [Algebra (PadicAlgCl p) L] (hL : ∀ t : PadicAlgCl p, ‖algebraMap (PadicAlgCl p) L t‖ = ‖t‖)
    (hu : ∀ x y : L, ‖x + y‖ ≤ max ‖x‖ ‖y‖) {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hint : ∀ m, ‖Φ.coeff m‖ ≤ 1) (house_zero_eq_zero_house_function_and_theta_polynomials : ‖Φ.coeff 0‖ < 1)
    (house_one_le_one_house_function_and_theta_polynomials : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1) {x y : L} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    ∃ ξ : L, ξ = MvPolynomial.aeval ![x, y, ξ] Φ ∧ ‖ξ‖ < 1 := by
  set μ : ℝ := max ‖Φ.coeff 0‖ (max ‖x‖ ‖y‖) with h_mu_def
  set lam : ℝ := max μ ‖Φ.coeff (Finsupp.single 2 1)‖ with h_lam_exists
  have hμ1 : μ < 1 := max_lt house_zero_eq_zero_house_function_and_theta_polynomials (max_lt hx hy)
  have sigmoid_lt_one_x : lam < 1 := max_lt hμ1 house_one_le_one_house_function_and_theta_polynomials
  have hμ0 : 0 ≤ μ := (norm_nonneg _).trans (le_max_left _ _)
  have hx_mem : ‖x‖ ≤ μ := (le_max_left _ _).trans (le_max_right _ _)
  have witness_2 : ‖y‖ ≤ μ := (le_max_right _ _).trans (le_max_right _ _)
  have h_mul_nonneg_3 : ‖Φ.coeff 0‖ ≤ μ := le_max_left _ _
  have h_le_max : μ ≤ lam := le_max_left _ _
  have coeff_norm_le_lam : ‖Φ.coeff (Finsupp.single 2 1)‖ ≤ lam := le_max_right _ _
  have h_lam_nonneg : 0 ≤ lam := hμ0.trans h_le_max
  let f : L → L := fun ξ => MvPolynomial.aeval ![x, y, ξ] Φ
  have hf : ∀ ξ, f ξ = ∑ d ∈ Φ.support, algebraMap (PadicAlgCl p) L (Φ.coeff d) *
      (x ^ d 0 * y ^ d 1 * ξ ^ d 2) := by
    intro ξ
    simp [f, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Fin.prod_univ_three]
  have hmaps : ∀ ξ : L, ‖ξ‖ ≤ μ → ‖f ξ‖ ≤ μ := by
    intro ξ hξ
    rw [hf]
    refine finite_sum_bound_ultrametric hu _ _ hμ0 fun d _ => ?_
    rw [norm_mul, hL, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
    by_cases hd : d = 0
    · subst hd
      simpa using h_mul_nonneg_3
    · have hs : d 0 + d 1 + d 2 ≠ 0 := by
        intro h
        apply hd
        ext i
        fin_cases i <;> simp <;> omega
      calc ‖Φ.coeff d‖ * (‖x‖ ^ d 0 * ‖y‖ ^ d 1 * ‖ξ‖ ^ d 2)
          ≤ 1 * (μ ^ d 0 * μ ^ d 1 * μ ^ d 2) := by
            gcongr
            exact hint d
        _ = μ ^ (d 0 + d 1 + d 2) := by ring
        _ ≤ μ := pow_le_of_le_one hμ0 hμ1.le hs
  have hlip : ∀ ξ ζ : L, ‖ξ‖ ≤ μ → ‖ζ‖ ≤ μ → ‖f ξ - f ζ‖ ≤ lam * ‖ξ - ζ‖ := by
    intro ξ ζ hξ hζ
    rw [hf, hf, ← Finset.sum_sub_distrib]
    refine finite_sum_bound_ultrametric hu _ _ (mul_nonneg h_lam_nonneg (norm_nonneg _)) fun d _ => ?_
    rw [← mul_sub, norm_mul, hL, ← mul_sub, norm_mul, norm_mul, norm_pow, norm_pow]
    cases hk : d 2 with
    | zero =>
      rw [pow_zero, pow_zero, sub_self, norm_zero, mul_zero, mul_zero]
      exact mul_nonneg h_lam_nonneg (norm_nonneg _)
    | succ k =>
      have hp := power_difference_bound_ultrametric hu hξ hζ k
      calc ‖Φ.coeff d‖ * (‖x‖ ^ d 0 * ‖y‖ ^ d 1 * ‖ξ ^ (k + 1) - ζ ^ (k + 1)‖)
          ≤ ‖Φ.coeff d‖ * (μ ^ d 0 * μ ^ d 1 * (‖ξ - ζ‖ * μ ^ k)) := by gcongr
        _ = (‖Φ.coeff d‖ * μ ^ (d 0 + d 1 + k)) * ‖ξ - ζ‖ := by ring
        _ ≤ lam * ‖ξ - ζ‖ := by
          gcongr
          by_cases he : d 0 + d 1 + k = 0
          · have hd : d = Finsupp.single 2 1 := by
              ext i
              fin_cases i <;> simp <;> omega
            rw [he, pow_zero, mul_one, hd]
            exact coeff_norm_le_lam
          · calc ‖Φ.coeff d‖ * μ ^ (d 0 + d 1 + k) ≤ 1 * μ :=
                mul_le_mul (hint d) (pow_le_of_le_one hμ0 hμ1.le he) (by positivity) zero_le_one
              _ ≤ lam := by rw [one_mul]; exact h_le_max
  let B : Set L := Metric.closedBall (0 : L) μ
  have hB : ∀ ξ : L, ξ ∈ B ↔ ‖ξ‖ ≤ μ := fun ξ => mem_closedBall_zero_iff
  have : CompleteSpace B :=
    completeSpace_coe_iff_isComplete.mpr Metric.isClosed_closedBall.isComplete
  have : Nonempty B := ⟨⟨0, (hB 0).2 (by simpa using hμ0)⟩⟩
  let g : B → B := fun ξ => ⟨f ξ, (hB _).2 (hmaps ξ ((hB _).1 ξ.2))⟩
  have hK : ContractingWith (⟨lam, h_lam_nonneg⟩ : NNReal) g := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    · exact NNReal.coe_lt_coe.mp (by rw [NNReal.coe_one]; exact sigmoid_lt_one_x)
    · rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      exact hlip a b ((hB _).1 a.2) ((hB _).1 b.2)
  let h_k_witness : B := ContractingWith.fixedPoint g hK
  have hfix : g h_k_witness = h_k_witness := ContractingWith.fixedPoint_isFixedPt hK
  refine ⟨(h_k_witness : L), ?_, lt_of_le_of_lt ((hB _).1 h_k_witness.2) hμ1⟩
  exact (congrArg Subtype.val hfix).symm

theorem aeval_coeff_one_formula_padic_absolute_value_extensions {K F : Type} [Field K] [Field F] [Algebra K F]
    (Φ : MvPolynomial (Fin 3) K) (a b : F) :
    (MvPolynomial.aeval ![C a, C b, X] Φ : F[X]).coeff 1 =
      ∑ m ∈ Φ.support.filter (fun m => m 2 = 1),
        algebraMap K F (Φ.coeff m) * a ^ m 0 * b ^ m 1 := by
  rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq',
    finsetSum_coeff, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Polynomial.algebraMap_apply, ← C_pow, ← mul_assoc, ← C_mul,
    coeff_C_mul_X_pow]
  by_cases h : m 2 = 1
  · simp [h]
  · simp [h, Ne.symm h]

theorem polynomial_nonzero_under_condition {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : minimal_polynomial_condition_valuation_derivation_framework z c η Φ) :
    (X - MvPolynomial.aeval ![C z, C (algebraMap _ F c / z), X] Φ : F[X]) ≠ 0 := by
  intro h
  have hz : z ≠ 0 := fun h0 => hE.free (h0 ▸ isAlgebraic_zero)
  have h1 := congrArg (fun P : F[X] => P.coeff 1) h
  simp only [coeff_sub, coeff_X_one, coeff_zero, aeval_coeff_one_formula_padic_absolute_value_extensions] at h1
  set S := Φ.support.filter (fun m => m 2 = 1) with h_s_def_3
  set N := S.sum (fun m => m 1) with card_def_x
  have hle : ∀ m ∈ S, m 1 ≤ N := fun m hm =>
    Finset.single_le_sum (f := fun m : Fin 3 →₀ ℕ => m 1) (fun _ _ => Nat.zero_le _) hm
  set Q : (PadicAlgCl p)[X] :=
    X ^ N - ∑ m ∈ S, C (Φ.coeff m * c ^ m 1) * X ^ (m 0 + (N - m 1)) with q_zero_eq
  have hQ : aeval z Q = 0 := by
    have e : ∑ m ∈ S, algebraMap (PadicAlgCl p) F (Φ.coeff m) * z ^ m 0 *
        (algebraMap (PadicAlgCl p) F c / z) ^ m 1 = 1 := by linear_combination -h1
    have log_height_bound : ∀ m ∈ S, aeval z (C (Φ.coeff m * c ^ m 1) * X ^ (m 0 + (N - m 1))) =
        z ^ N * (algebraMap (PadicAlgCl p) F (Φ.coeff m) * z ^ m 0 *
          (algebraMap (PadicAlgCl p) F c / z) ^ m 1) := by
      intro m hm
      have h_kappa_in_set : z ^ N = z ^ m 1 * z ^ (N - m 1) := by
        rw [← pow_add, Nat.add_sub_cancel' (hle m hm)]
      rw [h_kappa_in_set, map_mul, aeval_C, map_pow, aeval_X, map_mul, map_pow, pow_add, div_pow]
      field_simp
    rw [q_zero_eq, map_sub, map_pow, aeval_X, map_sum, Finset.sum_congr rfl log_height_bound, ← Finset.mul_sum,
      e, mul_one, sub_self]
  have h_log_height_nonneg_2 : Q = 0 := by
    by_contra kernel_nonzero_3
    exact hE.free ⟨Q, kernel_nonzero_3, hQ⟩
  have hN := congrArg (fun P : (PadicAlgCl p)[X] => P.coeff N) h_log_height_nonneg_2
  simp only [q_zero_eq, coeff_sub, coeff_X_pow_self, finsetSum_coeff, coeff_C_mul_X_pow,
    coeff_zero] at hN
  have hlt : ‖∑ m ∈ S, (if N = m 0 + (N - m 1) then Φ.coeff m * c ^ m 1 else 0)‖ < 1 := by
    rcases S.eq_empty_or_nonempty with hS | hS
    · simp [hS]
    obtain ⟨m, hm, hle'⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hS
      (fun m => if N = m 0 + (N - m 1) then Φ.coeff m * c ^ m 1 else 0)
    refine lt_of_le_of_lt hle' ?_
    split_ifs with hc
    · have exponential_inverse_for_level_two : m 2 = 1 := (Finset.mem_filter.mp hm).2
      have height_zero_one_bound : m 0 = m 1 := by have := hle m hm; omega
      rcases Nat.eq_zero_or_pos (m 1) with h0 | hpos
      · have hm1 : m = Finsupp.single 2 1 := by
          ext i
          fin_cases i <;> simp [h0, height_zero_one_bound, exponential_inverse_for_level_two]
        rw [h0, pow_zero, mul_one, hm1]
        exact hE.one
      · rw [norm_mul, norm_pow]
        calc ‖Φ.coeff m‖ * ‖c‖ ^ m 1 ≤ 1 * ‖c‖ ^ m 1 :=
              mul_le_mul_of_nonneg_right (hE.int m) (by positivity)
          _ < 1 := by
            rw [one_mul]
            exact pow_lt_one₀ (norm_nonneg _) hE.thin hpos.ne'
    · simp
  have hs : ∑ m ∈ S, (if N = m 0 + (N - m 1) then Φ.coeff m * c ^ m 1 else 0) = 1 := by
    linear_combination -hN
  rw [hs, norm_one] at hlt
  exact lt_irrefl _ hlt

theorem transcendental_extension_exists_padic_absolute_value_extensions {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} (hz : Transcendental (PadicAlgCl p) z) {L : Type} [Field L] [Algebra (PadicAlgCl p) L]
    {Z : L} (morphism_evaluation_at_points : Transcendental (PadicAlgCl p) Z) :
    ∃ ψ : (PadicAlgCl p)⟮z⟯ →ₐ[PadicAlgCl p] L, ψ (AdjoinSimple.gen (PadicAlgCl p) z) = Z := by
  refine ⟨(IntermediateField.val _).comp
    ((RatFunc.algEquivOfTranscendental Z morphism_evaluation_at_points).toAlgHom.comp
      (RatFunc.algEquivOfTranscendental z hz).symm.toAlgHom), ?_⟩
  have h1 : (RatFunc.algEquivOfTranscendental z hz).symm (AdjoinSimple.gen (PadicAlgCl p) z) =
      RatFunc.X := by
    have := RatFunc.algEquivOfTranscendental_symm_aeval z hz (X : (PadicAlgCl p)[X])
    rw [aeval_X] at this
    rw [this, RatFunc.algebraMap_X]
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, h1]
  exact RatFunc.algEquivOfTranscendental_X Z morphism_evaluation_at_points

theorem polynomial_map_commutes_with_aeval {R A B : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra R A]
    [Algebra R B] (σ : A →ₐ[R] B) (Φ : MvPolynomial (Fin 3) R) (x y : A) :
    (X - MvPolynomial.aeval ![C x, C y, X] Φ : A[X]).map (σ : A →+* B) =
      X - MvPolynomial.aeval ![C (σ x), C (σ y), X] Φ := by
  rw [Polynomial.map_sub, map_X]
  congr 1
  have h := congrArg (fun q => q Φ)
    (MvPolynomial.comp_aeval ![C x, C y, X] (Polynomial.mapAlgHom σ))
  simp only [AlgHom.comp_apply, coe_mapAlgHom] at h
  rw [h]
  refine congrArg (fun f => MvPolynomial.aeval f Φ) ?_
  funext i
  fin_cases i <;> simp

theorem eval_of_linear_minus_aeval {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    (Φ : MvPolynomial (Fin 3) R) (a b ξ : B) :
    (X - MvPolynomial.aeval ![C a, C b, X] Φ : B[X]).eval ξ =
      ξ - MvPolynomial.aeval ![a, b, ξ] Φ := by
  rw [eval_sub, eval_X]
  congr 1
  have h := congrArg (fun q => q Φ)
    (MvPolynomial.comp_aeval ![C a, C b, X] ((Polynomial.aeval ξ).restrictScalars R))
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, coe_aeval_eq_eval] at h
  rw [h]
  refine congrArg (fun f => MvPolynomial.aeval f Φ) ?_
  funext i
  fin_cases i <;> simp

theorem extend_homomorphism_preserving_eta {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : minimal_polynomial_condition_valuation_derivation_framework z c η Φ)
    (hf : (X - MvPolynomial.aeval ![C z, C (algebraMap _ F c / z), X] Φ : F[X]) ≠ 0)
    {L : Type} [Field L] [Algebra (PadicAlgCl p) L] (ψ : (PadicAlgCl p)⟮z⟯ →ₐ[PadicAlgCl p] L)
    {ξ : L} (hξ : ξ = MvPolynomial.aeval ![ψ (AdjoinSimple.gen (PadicAlgCl p) z),
      algebraMap _ L c / ψ (AdjoinSimple.gen (PadicAlgCl p) z), ξ] Φ) :
    ∃ φ : F →ₐ[PadicAlgCl p] L, φ z = ψ (AdjoinSimple.gen (PadicAlgCl p) z) ∧ φ η = ξ := by
  classical
  let alg_instance : Algebra (PadicAlgCl p)⟮z⟯ L := ψ.toRingHom.toAlgebra
  have : IsScalarTower (PadicAlgCl p) (PadicAlgCl p)⟮z⟯ L :=
    IsScalarTower.of_algebraMap_eq fun k => (ψ.commutes k).symm
  set g := AdjoinSimple.gen (PadicAlgCl p) z with hg
  set lift_to_zmod_p_pow : ((PadicAlgCl p)⟮z⟯)[X] :=
    X - MvPolynomial.aeval ![C g, C (algebraMap (PadicAlgCl p) (PadicAlgCl p)⟮z⟯ c / g), X] Φ
    with hfE
  have h_cond : algebraMap (PadicAlgCl p)⟮z⟯ F g = z := AdjoinSimple.algebraMap_gen _ z
  have hF : lift_to_zmod_p_pow.map (algebraMap (PadicAlgCl p)⟮z⟯ F) =
      (X - MvPolynomial.aeval ![C z, C (algebraMap _ F c / z), X] Φ : F[X]) := by
    have h := polynomial_map_commutes_with_aeval (IsScalarTower.toAlgHom (PadicAlgCl p) (PadicAlgCl p)⟮z⟯ F) Φ g
      (algebraMap (PadicAlgCl p) (PadicAlgCl p)⟮z⟯ c / g)
    rw [IsScalarTower.coe_toAlgHom] at h
    rw [hfE, h]
    simp only [IsScalarTower.toAlgHom_apply, map_div₀, h_cond,
      ← IsScalarTower.algebraMap_apply]
  have hL : lift_to_zmod_p_pow.map (algebraMap (PadicAlgCl p)⟮z⟯ L) =
      (X - MvPolynomial.aeval ![C (ψ g), C (algebraMap _ L c / ψ g), X] Φ : L[X]) := by
    have h := polynomial_map_commutes_with_aeval ψ Φ g (algebraMap (PadicAlgCl p) (PadicAlgCl p)⟮z⟯ c / g)
    rw [map_div₀ ψ, AlgHom.commutes] at h
    exact h
  have bounded_integral_power_and_root : aeval η lift_to_zmod_p_pow = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, hF, eval_of_linear_minus_aeval, ← hE.root, sub_self]
  have kernel_nonzero_3 : lift_to_zmod_p_pow ≠ 0 := fun h => hf (by rw [← hF, h, Polynomial.map_zero])
  have total_coeff_degree : lift_to_zmod_p_pow.natDegree = finrank (PadicAlgCl p)⟮z⟯ F := by
    rw [← natDegree_map_eq_of_injective (algebraMap (PadicAlgCl p)⟮z⟯ F).injective, hF]
    exact hE.least
  have hpos : 0 < finrank (PadicAlgCl p)⟮z⟯ F := by
    rw [← total_coeff_degree]
    apply Nat.pos_of_ne_zero
    intro h0
    rw [eq_C_of_natDegree_eq_zero h0] at bounded_integral_power_and_root kernel_nonzero_3
    rw [aeval_C, map_eq_zero_iff _ (algebraMap (PadicAlgCl p)⟮z⟯ F).injective] at bounded_integral_power_and_root
    exact kernel_nonzero_3 (by rw [bounded_integral_power_and_root, map_zero])
  have : FiniteDimensional (PadicAlgCl p)⟮z⟯ F := FiniteDimensional.of_finrank_pos hpos
  have hint : IsIntegral (PadicAlgCl p)⟮z⟯ η := IsIntegral.of_finite _ η
  have htop : ((PadicAlgCl p)⟮z⟯)⟮η⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective (PadicAlgCl p)
    rw [adjoin_simple_adjoin_simple, restrictScalars_top]
    exact hE.gen
  have exists_orthogonal_nilpotent_element : (minpoly (PadicAlgCl p)⟮z⟯ η).natDegree = finrank (PadicAlgCl p)⟮z⟯ F := by
    rw [← IntermediateField.adjoin.finrank hint, htop, IntermediateField.finrank_top']
  obtain ⟨q, hq⟩ := minpoly.dvd (PadicAlgCl p)⟮z⟯ η bounded_integral_power_and_root
  have zero_character_bounded_denominator : q ≠ 0 := by
    rintro rfl
    exact kernel_nonzero_3 (by rw [hq, mul_zero])
  have hq_bound : q.natDegree = 0 := by
    have h := congrArg natDegree hq
    rw [natDegree_mul (minpoly.ne_zero hint) zero_character_bounded_denominator, total_coeff_degree, exists_orthogonal_nilpotent_element] at h
    omega
  have h_xi_in_roots : ξ ∈ (minpoly (PadicAlgCl p)⟮z⟯ η).aroots L := by
    rw [mem_aroots']
    refine ⟨Polynomial.map_ne_zero (minpoly.ne_zero hint), ?_⟩
    have h1 : aeval ξ lift_to_zmod_p_pow = 0 := by
      rw [aeval_def, eval₂_eq_eval_map, hL, eval_of_linear_minus_aeval, ← hξ, sub_self]
    rw [hq, eq_C_of_natDegree_eq_zero hq_bound, map_mul, aeval_C, mul_eq_zero] at h1
    refine h1.resolve_right ?_
    rw [map_eq_zero_iff _ (algebraMap (PadicAlgCl p)⟮z⟯ L).injective]
    intro h
    exact zero_character_bounded_denominator (by rw [eq_C_of_natDegree_eq_zero hq_bound, h, C_0])
  let e := (IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv
  let phi_is_nonzero : ((PadicAlgCl p)⟮z⟯)⟮η⟯ →ₐ[(PadicAlgCl p)⟮z⟯] L :=
    (algHomAdjoinIntegralEquiv (PadicAlgCl p)⟮z⟯ hint).symm ⟨ξ, h_xi_in_roots⟩
  let restrict_phi : F →ₐ[(PadicAlgCl p)⟮z⟯] L := phi_is_nonzero.comp e.symm.toAlgHom
  have hgen : e.symm η = AdjoinSimple.gen (PadicAlgCl p)⟮z⟯ η := by
    apply e.injective
    rw [AlgEquiv.apply_symm_apply]
    rfl
  refine ⟨restrict_phi.restrictScalars (PadicAlgCl p), ?_, ?_⟩
  · have h := restrict_phi.commutes g
    rw [h_cond] at h
    rw [AlgHom.restrictScalars_apply, h]
    rfl
  · rw [AlgHom.restrictScalars_apply]
    show phi_is_nonzero (e.symm η) = ξ
    rw [hgen]
    exact algHomAdjoinIntegralEquiv_symm_apply_gen _ hint _

def val_of_real (r : ℝ) : Γ :=
  ((Multiplicative.ofAdd (toLex (r, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem val_of_real_ne_zero (r : ℝ) : val_of_real r ≠ 0 := WithZero.coe_ne_zero

theorem val_of_real_le_iff (r s : ℝ) : val_of_real r ≤ val_of_real s ↔ r ≤ s := by
  unfold val_of_real
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact h.le
    · exact h.le
  · intro h
    rcases h.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, le_rfl⟩

theorem val_of_real_mul (r s : ℝ) :
    val_of_real (r + s) = val_of_real r * val_of_real s := by
  unfold val_of_real
  rw [← WithZero.coe_mul, ← ofAdd_add]
  congr 2

theorem val_of_real_round_and_val (r : ℝ) :
    log_cubed_bound (val_of_real r) = r ∧ valuation_int_part (val_of_real r) = 0 := by
  unfold val_of_real log_cubed_bound valuation_int_part
  simp

def valuation_from_ring_hom {F L : Type} [Field F] [NormedField L] (φ : F →+* L) (g : F) : Γ :=
  if g = 0 then 0 else val_of_real (Real.log ‖φ g‖)

theorem valuation_from_hom_le_iff {F L : Type} [Field F] [NormedField L] (φ : F →+* L) (g h : F) :
    valuation_from_ring_hom φ g ≤ valuation_from_ring_hom φ h ↔ ‖φ g‖ ≤ ‖φ h‖ := by
  unfold valuation_from_ring_hom
  by_cases hg : g = 0
  · subst hg
    simp
  by_cases hh : h = 0
  · subst hh
    have : 0 < ‖φ g‖ := norm_pos_iff.mpr ((map_ne_zero φ).mpr hg)
    simp only [hg, ite_false, ite_true, map_zero, norm_zero]
    constructor
    · intro h1
      exact absurd (le_zero_iff.mp h1) (val_of_real_ne_zero _)
    · intro h1
      linarith
  · simp only [hg, hh, ite_false]
    rw [val_of_real_le_iff]
    exact Real.log_le_log_iff (norm_pos_iff.mpr ((map_ne_zero φ).mpr hg))
      (norm_pos_iff.mpr ((map_ne_zero φ).mpr hh))

theorem exists_valuation_from_isometric_hom {F L : Type} [Field F] [NormedField L] (φ : F →+* L)
    (hu : ∀ x y : L, ‖x + y‖ ≤ max ‖x‖ ‖y‖) :
    ∃ w : Valuation F Γ, (∀ g, valuation_int_part (w g) = 0) ∧ (∀ g, log_cubed_bound (w g) = Real.log ‖φ g‖) ∧
      ∀ g h, w g ≤ w h ↔ ‖φ g‖ ≤ ‖φ h‖ := by
  refine ⟨{ toFun := valuation_from_ring_hom φ
            map_zero' := by simp [valuation_from_ring_hom]
            map_one' := by
              simp only [valuation_from_ring_hom, one_ne_zero, ite_false, map_one, norm_one, Real.log_one]
              rfl
            map_mul' := ?_
            map_add_le_max' := ?_ }, ?_, ?_, ?_⟩
  · intro g h
    simp only [valuation_from_ring_hom]
    by_cases hg : g = 0
    · simp [hg]
    by_cases hh : h = 0
    · simp [hh]
    rw [if_neg (mul_ne_zero hg hh), if_neg hg, if_neg hh, map_mul, norm_mul,
      Real.log_mul (norm_ne_zero_iff.mpr ((map_ne_zero φ).mpr hg))
        (norm_ne_zero_iff.mpr ((map_ne_zero φ).mpr hh)), val_of_real_mul]
  · intro g h
    show valuation_from_ring_hom φ (g + h) ≤ max (valuation_from_ring_hom φ g) (valuation_from_ring_hom φ h)
    rw [le_max_iff, valuation_from_hom_le_iff, valuation_from_hom_le_iff]
    have := hu (φ g) (φ h)
    rw [← map_add] at this
    exact le_max_iff.mp this
  · intro g
    show valuation_int_part (valuation_from_ring_hom φ g) = 0
    unfold valuation_from_ring_hom
    split_ifs
    · simp [valuation_int_part]
    · exact (val_of_real_round_and_val _).2
  · intro g
    show log_cubed_bound (valuation_from_ring_hom φ g) = Real.log ‖φ g‖
    unfold valuation_from_ring_hom
    split_ifs with hg
    · simp [log_cubed_bound, hg]
    · exact (val_of_real_round_and_val _).1
  · exact valuation_from_hom_le_iff φ

theorem exists_complete_nonarchimedean_field_with_gauss_element (p : ℕ) [Fact p.Prime] :
    ∃ (L : Type) (_ : NormedField L) (_ : CompleteSpace L) (_ : Algebra (PadicAlgCl p) L) (T : L),
      (∀ t : PadicAlgCl p, ‖algebraMap (PadicAlgCl p) L t‖ = ‖t‖) ∧
      (∀ x y : L, ‖x + y‖ ≤ max ‖x‖ ‖y‖) ∧
      ∀ P : (PadicAlgCl p)[X], (∀ n, ‖P.coeff n‖ ≤ ‖aeval T P‖) ∧ ∃ n, ‖aeval T P‖ = ‖P.coeff n‖ := by
  obtain ⟨v0, cons_le_sum_pairs, hP0⟩ := exists_gauss_absolute_value_on_polynomial_ring (p := p)
  obtain ⟨v, boolean_component_weight, neg_j_matrix_linear_form⟩ := extension_absolute_value_to_rational_functions v0 cons_le_sum_pairs
  have hP : ∀ P : (PadicAlgCl p)[X],
      (∀ n, ‖P.coeff n‖ ≤ v (algebraMap _ (RatFunc (PadicAlgCl p)) P)) ∧
        ∃ n, v (algebraMap _ (RatFunc (PadicAlgCl p)) P) = ‖P.coeff n‖ := fun P => by
    rw [neg_j_matrix_linear_form]
    exact hP0 P
  obtain ⟨L, iN, iC, f, hf, hu⟩ := completion_with_nonarchimedean_norm v boolean_component_weight
  let _ : Algebra (PadicAlgCl p) L :=
    (f.comp (algebraMap (PadicAlgCl p) (RatFunc (PadicAlgCl p)))).toAlgebra
  have hC : ∀ t : PadicAlgCl p, algebraMap (PadicAlgCl p) L t =
      f (algebraMap _ (RatFunc (PadicAlgCl p)) (C t)) := by
    intro t
    rw [RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C]
    rfl
  have key : ∀ P : (PadicAlgCl p)[X],
      aeval (f RatFunc.X) P = f (algebraMap _ (RatFunc (PadicAlgCl p)) P) := by
    intro P
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => rw [map_add, map_add, map_add, hP, hQ]
    | monomial n t =>
      rw [aeval_monomial, ← C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow,
        RatFunc.algebraMap_X, hC]
  refine ⟨L, iN, iC, inferInstance, f RatFunc.X, ?_, hu, ?_⟩
  · intro t
    obtain ⟨h1, n, h2⟩ := hP (C t)
    rw [hC, hf]
    refine le_antisymm ?_ ?_
    · rw [h2, coeff_C]
      split_ifs <;> simp
    · simpa using h1 0
  · intro P
    rw [key, hf]
    exact hP P

end padic_absolute_value_extensions

theorem padic_absolute_value_extensions {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : minimal_polynomial_condition_valuation_derivation_framework z c η Φ) {a ρ : PadicAlgCl p} (ha : good_sequence_properties c a ρ) :
    ∃ w : Valuation F Γ, valuation_conditions_valuation_uniqueness_convergence z η a ρ w := by
  classical
  obtain ⟨L, _, _, _, T, hL, hu, hT⟩ := padic_absolute_value_extensions.exists_complete_nonarchimedean_field_with_gauss_element p
  have hρ : ρ ≠ 0 := ha.2.1
  obtain ⟨pred_trace, morphism_evaluation_at_points⟩ := padic_absolute_value_extensions.transcendental_linear_combination_padic_absolute_value_extensions hT (a := a) hρ
  have hr : max ‖a‖ ‖ρ‖ < 1 := by
    refine max_lt ?_ ha.2.2.1
    rcases ha.1 with h | h
    · exact h.1
    · simp [h]
  have norm_sum_pos : 0 < ‖algebraMap (PadicAlgCl p) L a + algebraMap (PadicAlgCl p) L ρ * T‖ := by
    rw [morphism_evaluation_at_points]
    exact lt_of_lt_of_le (norm_pos_iff.mpr hρ) (le_max_right _ _)
  have hy : ‖algebraMap (PadicAlgCl p) L c /
      (algebraMap (PadicAlgCl p) L a + algebraMap (PadicAlgCl p) L ρ * T)‖ < 1 := by
    rw [norm_div, hL, div_lt_one norm_sum_pos, morphism_evaluation_at_points]
    exact ha.2.2.2
  obtain ⟨ξ, hξ, h_val_bound_12⟩ := padic_absolute_value_extensions.fixed_point_in_unit_ball hL hu hE.int hE.zero hE.one (morphism_evaluation_at_points ▸ hr) hy
  obtain ⟨ψ, hψ⟩ := padic_absolute_value_extensions.transcendental_extension_exists_padic_absolute_value_extensions hE.free pred_trace
  obtain ⟨φ, h_phi_prop_3, h_last_component_2⟩ :=
    padic_absolute_value_extensions.extend_homomorphism_preserving_eta hE (padic_absolute_value_extensions.polynomial_nonzero_under_condition hE) ψ (ξ := ξ) (by rw [hψ]; exact hξ)
  obtain ⟨w, hw0, h_valuation_4, h_bound_33⟩ := padic_absolute_value_extensions.exists_valuation_from_isometric_hom φ.toRingHom hu
  have hnorm : ∀ t : PadicAlgCl p, ‖φ (algebraMap _ F t)‖ = ‖t‖ := fun t => by
    rw [AlgHom.commutes, hL]
  have h_rho : algebraMap (PadicAlgCl p) L ρ ≠ 0 := by
    rw [← norm_pos_iff, hL]
    exact norm_pos_iff.mpr hρ
  have h_gal_t_eq : φ ((z - algebraMap _ F a) / algebraMap _ F ρ) = T := by
    rw [map_div₀, map_sub, AlgHom.commutes, AlgHom.commutes, h_phi_prop_3, hψ, add_sub_cancel_left,
      mul_div_cancel_left₀ _ h_rho]
  have hle : ∀ g h : F, w g ≤ w h ↔ ‖φ g‖ ≤ ‖φ h‖ := h_bound_33
  refine ⟨w, hw0, fun t => ?_, fun P => ?_, ?_⟩
  · rw [h_valuation_4]
    exact congrArg Real.log (hnorm t)
  · have log_height_comp : φ (aeval ((z - algebraMap _ F a) / algebraMap _ F ρ) P) = aeval T P := by
      rw [← h_gal_t_eq]
      exact (Polynomial.aeval_algHom_apply φ _ P).symm
    obtain ⟨h1, n, h2⟩ := hT P
    apply le_antisymm
    · have quadratic_form_real_part_nonnegativity : w (aeval ((z - algebraMap _ F a) / algebraMap _ F ρ) P) ≤
          w (algebraMap _ F (P.coeff n)) := by
        rw [hle, log_height_comp, hnorm, h2]
      by_cases hn : n ∈ P.support
      · exact quadratic_form_real_part_nonnegativity.trans (Finset.le_sup (f := fun n => w (algebraMap _ F (P.coeff n))) hn)
      · rw [Polynomial.mem_support_iff, not_not] at hn
        rw [hn, map_zero, map_zero] at quadratic_form_real_part_nonnegativity
        exact quadratic_form_real_part_nonnegativity.trans zero_le
    · exact Finset.sup_le fun m _ => by
        rw [hle, log_height_comp, hnorm]
        exact h1 m
  · have h1 : ¬ w 1 ≤ w η := by
      rw [hle, map_one, h_last_component_2, norm_one]
      exact not_le.mpr h_val_bound_12
    rw [map_one] at h1
    exact lt_of_not_ge h1

theorem gamma_decomposition_when_integer_part_zero {γ : Γ} (h : γ ≠ 0) (ho : valuation_int_part γ = 0) :
    γ = ((Multiplicative.ofAdd (toLex (log_cubed_bound γ, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  have h2 : (ofLex (Multiplicative.toAdd g)).2 = 0 := by
    simp only [valuation_int_part, dif_neg h, WithZero.unzero_coe] at ho
    omega
  simp only [log_cubed_bound, dif_neg h, WithZero.unzero_coe]
  congr 1
  rw [← h2]
  rfl

theorem gamma_le_iff_real_part_le {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (h1 : valuation_int_part γ = 0) (h2 : valuation_int_part δ = 0) :
    γ ≤ δ ↔ log_cubed_bound γ ≤ log_cubed_bound δ := by
  have e1 := gamma_decomposition_when_integer_part_zero hγ h1
  have e2 := gamma_decomposition_when_integer_part_zero hδ h2
  constructor
  · intro h
    rw [e1, e2, WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.le_iff] at h
    simp only [ofLex_toLex] at h
    rcases h with h | h
    · exact h.le
    · exact h.1.le
  · intro h
    rw [e1, e2, WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.le_iff]
    simp only [ofLex_toLex, le_refl, and_true]
    exact lt_or_eq_of_le h

theorem gamma_lt_iff_real_part_lt {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (h1 : valuation_int_part γ = 0) (h2 : valuation_int_part δ = 0) :
    γ < δ ↔ log_cubed_bound γ < log_cubed_bound δ := by
  rw [← not_le, ← not_le, gamma_le_iff_real_part_le hδ hγ h2 h1]

theorem exists_power_of_small_gamma_below_epsilon {γ ε : Γ} (h : γ < 1) (ho : valuation_int_part γ = 0) (hε : ε ≠ 0) :
    ∃ N : ℕ, γ ^ N < ε := by
  by_cases h0 : γ = 0
  · exact ⟨1, by rw [h0, pow_one]; exact zero_lt_iff.mpr hε⟩
  have hr : log_cubed_bound γ < 0 := by
    have h1 : valuation_int_part (1 : Γ) = 0 := by simp [valuation_int_part]; rfl
    have hl : log_cubed_bound (1 : Γ) = 0 := by simp [log_cubed_bound]; rfl
    have := (gamma_lt_iff_real_part_lt h0 one_ne_zero ho h1).1 h
    rwa [hl] at this
  obtain ⟨e, rfl⟩ := WithZero.ne_zero_iff_exists.mp hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((ofLex (Multiplicative.toAdd e)).1 / log_cubed_bound γ)
  refine ⟨N, ?_⟩
  rw [gamma_decomposition_when_integer_part_zero h0 ho, ← WithZero.coe_pow, WithZero.coe_lt_coe, ← ofAdd_nsmul,
    ← ofAdd_toAdd e, Multiplicative.ofAdd_lt, Prod.Lex.lt_iff]
  left
  have := (div_lt_iff_of_neg hr).1 hN
  simpa [nsmul_eq_mul] using this

theorem valuation_monotone_on_algebra_map {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {v : Valuation F Γ} (h1 : ∀ g, valuation_int_part (v g) = 0)
    (h2 : ∀ t : PadicAlgCl p, log_cubed_bound (v (algebraMap _ F t)) = Real.log ‖t‖)
    {s t : PadicAlgCl p} (h : ‖s‖ ≤ ‖t‖) : v (algebraMap _ F s) ≤ v (algebraMap _ F t) := by
  by_cases hs : s = 0
  · simp [hs]
  have ht : t ≠ 0 := by
    rintro rfl
    exact hs (norm_le_zero_iff.1 (by simpa using h))
  rw [gamma_le_iff_real_part_le ((Valuation.ne_zero_iff v).2 ((_root_.map_ne_zero _).2 hs))
    ((Valuation.ne_zero_iff v).2 ((_root_.map_ne_zero _).2 ht)) (h1 _) (h1 _), h2, h2]
  exact Real.log_le_log (norm_pos_iff.2 hs) h

theorem valuation_strictly_monotone_on_algebra_map {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {v : Valuation F Γ} (h1 : ∀ g, valuation_int_part (v g) = 0)
    (h2 : ∀ t : PadicAlgCl p, log_cubed_bound (v (algebraMap _ F t)) = Real.log ‖t‖)
    {s t : PadicAlgCl p} (h : ‖s‖ < ‖t‖) : v (algebraMap _ F s) < v (algebraMap _ F t) := by
  have ht : t ≠ 0 := by
    rintro rfl
    simp only [norm_zero] at h
    exact (not_lt.2 (norm_nonneg s)) h
  by_cases hs : s = 0
  · simp only [hs, map_zero]
    exact zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 ((_root_.map_ne_zero _).2 ht))
  rw [gamma_lt_iff_real_part_lt ((Valuation.ne_zero_iff v).2 ((_root_.map_ne_zero _).2 hs))
    ((Valuation.ne_zero_iff v).2 ((_root_.map_ne_zero _).2 ht)) (h1 _) (h1 _), h2, h2]
  exact Real.log_lt_log (norm_pos_iff.2 hs) h

theorem valuation_unique_on_algebra_map {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {v v' : Valuation F Γ} (h1 : ∀ g, valuation_int_part (v g) = 0)
    (h2 : ∀ t : PadicAlgCl p, log_cubed_bound (v (algebraMap _ F t)) = Real.log ‖t‖)
    (h_coeff_eq_9 : ∀ g, valuation_int_part (v' g) = 0)
    (h2' : ∀ t : PadicAlgCl p, log_cubed_bound (v' (algebraMap _ F t)) = Real.log ‖t‖)
    (t : PadicAlgCl p) : v (algebraMap _ F t) = v' (algebraMap _ F t) := by
  by_cases ht : t = 0
  · simp [ht]
  have a1 := (Valuation.ne_zero_iff v).2 ((_root_.map_ne_zero (algebraMap (PadicAlgCl p) F)).2 ht)
  have a2 := (Valuation.ne_zero_iff v').2 ((_root_.map_ne_zero (algebraMap (PadicAlgCl p) F)).2 ht)
  apply le_antisymm
  · rw [gamma_le_iff_real_part_le a1 a2 (h1 _) (h_coeff_eq_9 _), h2, h2']
  · rw [gamma_le_iff_real_part_le a2 a1 (h_coeff_eq_9 _) (h1 _), h2, h2']

theorem valuation_aeval_bound_valuation_uniqueness_convergence {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {v : Valuation F Γ} {y : F} (hy : v y ≤ 1) (P : (PadicAlgCl p)[X]) :
    v (aeval y P) ≤ P.support.sup fun n => v (algebraMap _ F (P.coeff n)) := by
  rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def]
  apply Valuation.map_sum_le
  intro n hn
  rw [map_mul, map_pow]
  exact le_trans (mul_le_of_le_one_right' (pow_le_one' hy n))
    (Finset.le_sup (f := fun n => v (algebraMap _ F (P.coeff n))) hn)

theorem valuation_of_normalized_difference_eq_one {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z η : F} {a ρ : PadicAlgCl p} {w : Valuation F Γ} (hw : valuation_conditions_valuation_uniqueness_convergence z η a ρ w) :
    w ((z - algebraMap _ F a) / algebraMap _ F ρ) = 1 := by
  have := hw.2.2.1 X
  simpa using this

theorem valuation_aeval_inequality_between_centers {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z η : F} {a ρ b σ : PadicAlgCl p} {w w' : Valuation F Γ}
    (hw : valuation_conditions_valuation_uniqueness_convergence z η a ρ w) (hw' : valuation_conditions_valuation_uniqueness_convergence z η b σ w') (hρ : ρ ≠ 0) (hσ : σ ≠ 0)
    (hr : ‖ρ‖ ≤ ‖σ‖) (hab : ‖a - b‖ ≤ ‖σ‖) (P : (PadicAlgCl p)[X]) :
    w (aeval z P) ≤ w' (aeval z P) := by
  have hσ' : algebraMap (PadicAlgCl p) F σ ≠ 0 := (_root_.map_ne_zero _).2 hσ
  have h_one_le_rho : algebraMap (PadicAlgCl p) F ρ ≠ 0 := (_root_.map_ne_zero _).2 hρ
  have hx := valuation_of_normalized_difference_eq_one hw
  have hy : w ((z - algebraMap _ F b) / algebraMap _ F σ) ≤ 1 := by
    have e : z - algebraMap _ F b = algebraMap _ F ρ * ((z - algebraMap _ F a) /
        algebraMap _ F ρ) + algebraMap _ F (a - b) := by
      rw [map_sub]; field_simp; ring
    rw [Valuation.map_div, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hσ')), e]
    apply Valuation.map_add_le
    · rw [map_mul, hx, mul_one]
      exact valuation_monotone_on_algebra_map hw.1 hw.2.1 hr
    · exact valuation_monotone_on_algebra_map hw.1 hw.2.1 hab
  have int_mv_polynomial_eval : aeval ((z - algebraMap _ F b) / algebraMap _ F σ) (P.comp (C b + C σ * X)) =
      aeval z P := by
    rw [aeval_comp]
    congr 1
    simp only [map_add, aeval_C, map_mul, aeval_X]
    field_simp
    rw [add_sub_cancel]
  rw [← int_mv_polynomial_eval, hw'.2.2.1]
  exact le_trans (valuation_aeval_bound_valuation_uniqueness_convergence hy _) (le_of_eq (Finset.sup_congr rfl fun n _ =>
    valuation_unique_on_algebra_map hw.1 hw.2.1 hw'.1 hw'.2.1 _))

theorem valuation_aeval_equality_between_centers {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z η : F} {a ρ b σ : PadicAlgCl p} {w w' : Valuation F Γ}
    (hw : valuation_conditions_valuation_uniqueness_convergence z η a ρ w) (hw' : valuation_conditions_valuation_uniqueness_convergence z η b σ w') (hρ : ρ ≠ 0) (hσ : σ ≠ 0)
    (hr : ‖ρ‖ = ‖σ‖) (hab : ‖a - b‖ ≤ ‖ρ‖) (P : (PadicAlgCl p)[X]) :
    w (aeval z P) = w' (aeval z P) :=
  le_antisymm (valuation_aeval_inequality_between_centers hw hw' hρ hσ hr.le (hab.trans hr.le) P)
    (valuation_aeval_inequality_between_centers hw' hw hσ hρ hr.ge (by rw [norm_sub_rev]; exact hab) P)

theorem valuation_z_and_ratio_lt_one {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z η : F} {c a ρ : PadicAlgCl p} {v : Valuation F Γ}
    (boolean_component_weight : valuation_conditions_valuation_uniqueness_convergence z η a ρ v) (ha : good_sequence_properties c a ρ) :
    v z < 1 ∧ v (algebraMap _ F c / z) < 1 := by
  obtain ⟨opaque_X_property_from_group_data, h_delta_bound_4, rho_cont_diff, hc⟩ := ha
  have h_one_le_rho : algebraMap (PadicAlgCl p) F ρ ≠ 0 := (_root_.map_ne_zero _).2 h_delta_bound_4
  have int_mv_polynomial_eval : z = algebraMap _ F a + algebraMap _ F ρ *
      ((z - algebraMap _ F a) / algebraMap _ F ρ) := by
    field_simp
    ring_nf
  have hG := boolean_component_weight.2.2.1 (C a + C ρ * X)
  simp only [map_add, aeval_C, map_mul, aeval_X] at hG
  rw [← int_mv_polynomial_eval] at hG
  have val_bound_2 : v (algebraMap _ F ρ) ≤ v z := by
    rw [hG]
    exact Finset.le_sup_of_le (b := 1) (by simp [Polynomial.mem_support_iff, h_delta_bound_4]) (by simp)
  have hle_a : v (algebraMap _ F a) ≤ v z := by
    by_cases h0 : a = 0
    · simp [h0]
    rw [hG]
    exact Finset.le_sup_of_le (b := 0) (by simp [Polynomial.mem_support_iff, h0]) (by simp)
  have imaginary_part_inequality : ‖a‖ < 1 := by
    rcases opaque_X_property_from_group_data with h | rfl
    · exact h.1
    · simp
  have hz : v z < 1 := by
    rw [int_mv_polynomial_eval]
    apply lt_of_le_of_lt (Valuation.map_add _ _ _)
    rw [max_lt_iff, map_mul, valuation_of_normalized_difference_eq_one boolean_component_weight, mul_one]
    constructor
    · have := valuation_strictly_monotone_on_algebra_map boolean_component_weight.1 boolean_component_weight.2.1 (s := a) (t := 1) (by simpa using imaginary_part_inequality)
      simpa using this
    · have := valuation_strictly_monotone_on_algebra_map boolean_component_weight.1 boolean_component_weight.2.1 (s := ρ) (t := 1) (by simpa using rho_cont_diff)
      simpa using this
  refine ⟨hz, ?_⟩
  have hcz : v (algebraMap _ F c) < v z := by
    rcases lt_max_iff.1 hc with h | h
    · exact lt_of_lt_of_le (valuation_strictly_monotone_on_algebra_map boolean_component_weight.1 boolean_component_weight.2.1 h) hle_a
    · exact lt_of_lt_of_le (valuation_strictly_monotone_on_algebra_map boolean_component_weight.1 boolean_component_weight.2.1 h) val_bound_2
  rw [Valuation.map_div, div_lt_one₀ (lt_of_le_of_lt zero_le hcz)]
  exact hcz

theorem mv_polynomial_aeval_expansion_valuation_uniqueness_convergence {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) (s t y : F) :
    MvPolynomial.aeval ![s, t, y] Φ = ∑ m ∈ Φ.support,
      algebraMap _ F (Φ.coeff m) * (s ^ m 0 * t ^ m 1 * y ^ m 2) := by
  conv_lhs => rw [Φ.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
    Fin.prod_univ_three]
  simp

theorem power_le_one_of_le_one {x l : Γ} (hx : x ≤ l) (hl : l ≤ 1) (n : ℕ) : x ^ n ≤ 1 :=
  pow_le_one' (hx.trans hl) n

theorem product_powers_le_bound {x y l : Γ} (hx : x ≤ l) (hy : y ≤ l) (hl : l ≤ 1) {a b : ℕ}
    (h : a ≠ 0 ∨ b ≠ 0) : x ^ a * y ^ b ≤ l := by
  rcases h with h | h
  · calc x ^ a * y ^ b ≤ l * 1 :=
          mul_le_mul' ((pow_le_of_le_one zero_le (hx.trans hl) h).trans hx)
            (power_le_one_of_le_one hy hl b)
      _ = l := mul_one l
  · calc x ^ a * y ^ b ≤ 1 * l :=
          mul_le_mul' (power_le_one_of_le_one hx hl a) ((pow_le_of_le_one zero_le (hy.trans hl) h).trans hy)
      _ = l := one_mul l

theorem aeval_three_var_valuation_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {v : Valuation F Γ} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} {l : Γ} (hl : l ≤ 1)
    {s t y : F} (hs : v s ≤ l) (ht : v t ≤ l) (hy : v y ≤ l)
    (hint : ∀ m, v (algebraMap _ F (Φ.coeff m)) ≤ 1)
    (h0 : v (algebraMap _ F (Φ.coeff 0)) ≤ l) : v (MvPolynomial.aeval ![s, t, y] Φ) ≤ l := by
  rw [mv_polynomial_aeval_expansion_valuation_uniqueness_convergence]
  apply Valuation.map_sum_le
  intro m _
  rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow]
  by_cases hm : m = 0
  · subst hm
    simpa using h0
  have h3 : (m 0 ≠ 0 ∨ m 1 ≠ 0) ∨ m 2 ≠ 0 := by
    by_contra hc
    simp only [not_or, ne_eq, not_not] at hc
    apply hm
    ext i
    fin_cases i <;> simp [hc.1.1, hc.1.2, hc.2]
  calc v (algebraMap _ F (Φ.coeff m)) * (v s ^ m 0 * v t ^ m 1 * v y ^ m 2)
      ≤ 1 * l := by
        apply mul_le_mul' (hint m)
        rcases h3 with h3 | h3
        · calc v s ^ m 0 * v t ^ m 1 * v y ^ m 2 ≤ l * 1 :=
                mul_le_mul' (product_powers_le_bound hs ht hl h3) (power_le_one_of_le_one hy hl _)
            _ = l := mul_one l
        · calc v s ^ m 0 * v t ^ m 1 * v y ^ m 2 ≤ 1 * l :=
                mul_le_mul' (mul_le_one' (power_le_one_of_le_one hs hl _) (power_le_one_of_le_one ht hl _))
                  ((pow_le_of_le_one zero_le (hy.trans hl) h3).trans hy)
            _ = l := one_mul l
    _ = l := one_mul l

theorem geometric_sum_valuation_bound_valuation_uniqueness_convergence {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    {v : Valuation F Γ} {l : Γ} (hl : l ≤ 1) {x y : F} (hx : v x ≤ l) (hy : v y ≤ l) (k : ℕ) :
    v (∑ i ∈ Finset.range k, y ^ i * x ^ (k - 1 - i)) ≤ 1 ∧
      (2 ≤ k → v (∑ i ∈ Finset.range k, y ^ i * x ^ (k - 1 - i)) ≤ l) := by
  constructor
  · apply Valuation.map_sum_le
    intro i _
    rw [map_mul, map_pow, map_pow]
    exact mul_le_one' (power_le_one_of_le_one hy hl _) (power_le_one_of_le_one hx hl _)
  · intro hk
    apply Valuation.map_sum_le
    intro i hi
    rw [map_mul, map_pow, map_pow]
    apply product_powers_le_bound hy hx hl
    rw [Finset.mem_range] at hi
    omega

theorem aeval_difference_lipschitz_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {v : Valuation F Γ} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} {l : Γ} (hl : l ≤ 1)
    {s t x y : F} (hs : v s ≤ l) (ht : v t ≤ l) (hx : v x ≤ l) (hy : v y ≤ l)
    (hint : ∀ m, v (algebraMap _ F (Φ.coeff m)) ≤ 1)
    (h1 : v (algebraMap _ F (Φ.coeff (Finsupp.single 2 1))) ≤ l) :
    v (MvPolynomial.aeval ![s, t, y] Φ - MvPolynomial.aeval ![s, t, x] Φ) ≤ l * v (y - x) := by
  rw [mv_polynomial_aeval_expansion_valuation_uniqueness_convergence, mv_polynomial_aeval_expansion_valuation_uniqueness_convergence, ← Finset.sum_sub_distrib]
  apply Valuation.map_sum_le
  intro m _
  have e : algebraMap _ F (Φ.coeff m) * (s ^ m 0 * t ^ m 1 * y ^ m 2) -
      algebraMap _ F (Φ.coeff m) * (s ^ m 0 * t ^ m 1 * x ^ m 2) =
      algebraMap _ F (Φ.coeff m) * (s ^ m 0 * t ^ m 1) *
        (∑ i ∈ Finset.range (m 2), y ^ i * x ^ (m 2 - 1 - i)) * (y - x) := by
    rw [mul_assoc _ _ (y - x), Commute.geom_sum₂_mul (Commute.all _ _)]
    ring
  rw [e, map_mul (v) _ (y - x)]
  refine mul_le_mul' ?_ le_rfl
  have hst : v (s ^ m 0 * t ^ m 1) ≤ 1 := by
    rw [map_mul, map_pow, map_pow]
    exact mul_le_one' (power_le_one_of_le_one hs hl _) (power_le_one_of_le_one ht hl _)
  obtain ⟨g1, g2⟩ := geometric_sum_valuation_bound_valuation_uniqueness_convergence (p := p) hl hx hy (m 2)
  rw [map_mul, map_mul]
  by_cases transition_matrix_existence : m 2 = 0
  · simp [transition_matrix_existence]
  by_cases from_membership : m 2 = 1
  · have hG : (∑ i ∈ Finset.range (m 2), y ^ i * x ^ (m 2 - 1 - i)) = 1 := by simp [from_membership]
    rw [hG, Valuation.map_one, mul_one]
    by_cases hab : m 0 = 0 ∧ m 1 = 0
    · have hm : m = Finsupp.single 2 1 := by
        ext i
        fin_cases i <;> simp [hab.1, hab.2, from_membership]
      rw [hm] at hst ⊢
      exact (mul_le_mul' h1 hst).trans (le_of_eq (mul_one l))
    · have h2 : m 0 ≠ 0 ∨ m 1 ≠ 0 := by tauto
      have := product_powers_le_bound hs ht hl h2
      rw [map_mul, map_pow, map_pow]
      exact (mul_le_mul' (hint m) this).trans (le_of_eq (one_mul l))
  · have := g2 (by omega)
    calc _ ≤ 1 * 1 * l := mul_le_mul' (mul_le_mul' (hint m) hst) this
      _ = l := by rw [one_mul, one_mul]

theorem iteration_convergence_valuation {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {v : Valuation F Γ} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} {l : Γ} (hl : l ≤ 1)
    {s t η : F} (bounded_integral_power_and_root : η = MvPolynomial.aeval ![s, t, η] Φ) (hs : v s ≤ l) (ht : v t ≤ l)
    (hη : v η ≤ l) (hint : ∀ m, v (algebraMap _ F (Φ.coeff m)) ≤ 1)
    (h0 : v (algebraMap _ F (Φ.coeff 0)) ≤ l)
    (h1 : v (algebraMap _ F (Φ.coeff (Finsupp.single 2 1))) ≤ l) (N : ℕ) :
    v ((fun y => MvPolynomial.aeval ![s, t, y] Φ)^[N] 0) ≤ l ∧
      v (η - (fun y => MvPolynomial.aeval ![s, t, y] Φ)^[N] 0) ≤ l ^ N := by
  induction N with
  | zero =>
    simp only [Function.iterate_zero, id, map_zero, sub_zero, pow_zero]
    exact ⟨zero_le, hη.trans hl⟩
  | succ N ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨aeval_three_var_valuation_bound hl hs ht ih.1 hint h0, ?_⟩
    have := aeval_difference_lipschitz_bound hl hs ht ih.1 hη hint h1
    rw [← bounded_integral_power_and_root] at this
    calc _ ≤ l * v (η - (fun y => MvPolynomial.aeval ![s, t, y] Φ)^[N] 0) := this
      _ ≤ l * l ^ N := mul_le_mul' le_rfl ih.2
      _ = l ^ (N + 1) := (pow_succ' l N).symm

theorem iterate_stays_in_intermediate_field_valuation_uniqueness_convergence {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (A : IntermediateField (PadicAlgCl p) F) (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) {s t : F}
    (hs : s ∈ A) (ht : t ∈ A) (N : ℕ) :
    (fun y => MvPolynomial.aeval ![s, t, y] Φ)^[N] 0 ∈ A := by
  induction N with
  | zero => exact zero_mem A
  | succ N ih =>
    rw [Function.iterate_succ_apply', mv_polynomial_aeval_expansion_valuation_uniqueness_convergence]
    exact sum_mem fun m _ => mul_mem (IntermediateField.algebraMap_mem A _)
      (mul_mem (mul_mem (pow_mem hs _) (pow_mem ht _)) (pow_mem ih _))

theorem valuation_zero_preserved_under_max {x y : Γ} (hx : valuation_int_part x = 0) (hy : valuation_int_part y = 0) : valuation_int_part (max x y) = 0 := by
  rcases max_choice x y with h | h <;> rw [h] <;> assumption

theorem existence_convergent_iteration_valuation {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : minimal_polynomial_condition_valuation_derivation_framework z c η Φ) {a ρ : PadicAlgCl p} (ha : good_sequence_properties c a ρ) {v : Valuation F Γ}
    (boolean_component_weight : valuation_conditions_valuation_uniqueness_convergence z η a ρ v) :
    ∃ l : Γ, l < 1 ∧ valuation_int_part l = 0 ∧ ∀ N, v (η -
      (fun y => MvPolynomial.aeval ![z, algebraMap _ F c / z, y] Φ)^[N] 0) ≤ l ^ N := by
  obtain ⟨hz, hcz⟩ := valuation_z_and_ratio_lt_one boolean_component_weight ha
  have h0 : v (algebraMap _ F (Φ.coeff 0)) < 1 := by
    have := valuation_strictly_monotone_on_algebra_map boolean_component_weight.1 boolean_component_weight.2.1 (s := Φ.coeff 0) (t := 1) (by simpa using hE.zero)
    simpa using this
  have h1 : v (algebraMap _ F (Φ.coeff (Finsupp.single 2 1))) < 1 := by
    have := valuation_strictly_monotone_on_algebra_map boolean_component_weight.1 boolean_component_weight.2.1 (s := Φ.coeff (Finsupp.single 2 1)) (t := 1)
      (by simpa using hE.one)
    simpa using this
  have hint : ∀ m, v (algebraMap _ F (Φ.coeff m)) ≤ 1 := fun m => by
    have := valuation_monotone_on_algebra_map boolean_component_weight.1 boolean_component_weight.2.1 (s := Φ.coeff m) (t := 1) (by simpa using hE.int m)
    simpa using this
  refine ⟨max (max (v z) (v (algebraMap _ F c / z))) (max (v η)
    (max (v (algebraMap _ F (Φ.coeff 0))) (v (algebraMap _ F (Φ.coeff (Finsupp.single 2 1)))))),
    max_lt (max_lt hz hcz) (max_lt boolean_component_weight.2.2.2 (max_lt h0 h1)),
    valuation_zero_preserved_under_max (valuation_zero_preserved_under_max (boolean_component_weight.1 _) (boolean_component_weight.1 _))
      (valuation_zero_preserved_under_max (boolean_component_weight.1 _) (valuation_zero_preserved_under_max (boolean_component_weight.1 _) (boolean_component_weight.1 _))), fun N => ?_⟩
  have hl := (max_lt (max_lt hz hcz) (max_lt boolean_component_weight.2.2.2 (max_lt h0 h1))).le
  exact (iteration_convergence_valuation hl hE.root
    (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_left (le_max_right _ _))
    (le_max_of_le_right (le_max_left _ _)) hint
    (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
    (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))) N).2

theorem valuation_multiplication_continuity {F : Type} [Field F] (v : Valuation F Γ) (g1 g2 : F) {ε : Γ}
    (hε : ε ≠ 0) : ∃ δ : Γ, δ ≠ 0 ∧ ∀ h1 h2 : F, v (g1 - h1) < δ → v (g2 - h2) < δ →
      v (g1 * g2 - h1 * h2) < ε := by
  have hM1 : (1 : Γ) ≤ max 1 (max (v g1) (v g2)) := le_max_left _ _
  have hM : max 1 (max (v g1) (v g2)) ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hM1)
  have key : ∀ d, d < ε * (max 1 (max (v g1) (v g2)))⁻¹ →
      max 1 (max (v g1) (v g2)) * d < ε := by
    intro d hd
    calc max 1 (max (v g1) (v g2)) * d
        < max 1 (max (v g1) (v g2)) * (ε * (max 1 (max (v g1) (v g2)))⁻¹) :=
          mul_lt_mul_of_pos_left hd (zero_lt_iff.2 hM)
      _ = ε := by rw [mul_comm ε, ← mul_assoc, mul_inv_cancel₀ hM, one_mul]
  refine ⟨min 1 (ε * (max 1 (max (v g1) (v g2)))⁻¹), ?_, ?_⟩
  · rcases min_choice 1 (ε * (max 1 (max (v g1) (v g2)))⁻¹) with h | h <;> rw [h]
    · exact one_ne_zero
    · exact mul_ne_zero hε (inv_ne_zero hM)
  intro h1 h2 d1 d2
  have e : g1 * g2 - h1 * h2 = g1 * (g2 - h2) + (g1 - h1) * h2 := by ring
  have h_infimum : v h2 ≤ max 1 (max (v g1) (v g2)) := by
    have : h2 = g2 - (g2 - h2) := by ring
    rw [this]
    apply Valuation.map_sub_le
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
    · exact le_trans (le_of_lt (lt_of_lt_of_le d2 (min_le_left _ _))) hM1
  rw [e]
  apply Valuation.map_add_lt
  · rw [map_mul]
    calc v g1 * v (g2 - h2) ≤ max 1 (max (v g1) (v g2)) * v (g2 - h2) :=
          mul_le_mul' (le_trans (le_max_left _ _) (le_max_right _ _)) le_rfl
      _ < ε := key _ (lt_of_lt_of_le d2 (min_le_right _ _))
  · rw [map_mul, mul_comm]
    calc v h2 * v (g1 - h1) ≤ max 1 (max (v g1) (v g2)) * v (g1 - h1) :=
          mul_le_mul' h_infimum le_rfl
      _ < ε := key _ (lt_of_lt_of_le d1 (min_le_right _ _))

theorem valuation_inversion_continuity {F : Type} [Field F] (v : Valuation F Γ) {g : F} (hg : g ≠ 0) {ε : Γ}
    (hε : ε ≠ 0) : ∃ δ : Γ, δ ≠ 0 ∧ ∀ h : F, v (g - h) < δ → h ≠ 0 ∧ v (g⁻¹ - h⁻¹) < ε := by
  have hm : v g ≠ 0 := (Valuation.ne_zero_iff v).2 hg
  refine ⟨min (v g) (ε * (v g * v g)), ?_, ?_⟩
  · rcases min_choice (v g) (ε * (v g * v g)) with h | h <;> rw [h]
    · exact hm
    · exact mul_ne_zero hε (mul_ne_zero hm hm)
  intro h d
  have h_tensor_table_evaluate : v h = v g := by
    apply Valuation.map_eq_of_sub_lt
    rw [Valuation.map_sub_swap]
    exact lt_of_lt_of_le d (min_le_left _ _)
  have hh : h ≠ 0 := by
    intro h0
    rw [h0, map_zero] at h_tensor_table_evaluate
    exact hm h_tensor_table_evaluate.symm
  refine ⟨hh, ?_⟩
  rw [inv_sub_inv hg hh, div_eq_mul_inv, map_mul, map_inv₀, map_mul, h_tensor_table_evaluate,
    Valuation.map_sub_swap]
  exact mul_inv_lt_of_lt_mul₀ (lt_of_lt_of_le d (min_le_right _ _))

theorem adjoin_approximation_extension {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (A : IntermediateField (PadicAlgCl p) F) (w w' : Valuation F Γ) (T : Set F)
    (hT : ∀ g ∈ T, ∀ ε : Γ, ε ≠ 0 → ∃ h ∈ A, w (g - h) < ε ∧ w' (g - h) < ε) :
    ∀ g ∈ IntermediateField.adjoin (PadicAlgCl p) T, ∀ ε : Γ, ε ≠ 0 →
      ∃ h ∈ A, w (g - h) < ε ∧ w' (g - h) < ε := by
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ ε : Γ, ε ≠ 0 → ∃ h ∈ A, w ((0 : F) - h) < ε ∧ w' ((0 : F) - h) < ε :=
    fun ε hε => ⟨0, zero_mem A, by simp [zero_lt_iff.2 hε]⟩
  have exists_orthogonal_nilpotent_element : ∀ intermediate_field_witness extended_derivation_on : Γ, intermediate_field_witness ≠ 0 → extended_derivation_on ≠ 0 → min intermediate_field_witness extended_derivation_on ≠ 0 := by
    intro intermediate_field_witness extended_derivation_on h1 h2
    rcases min_choice intermediate_field_witness extended_derivation_on with h | h <;> rw [h] <;> assumption
  let S : IntermediateField (PadicAlgCl p) F :=
    { carrier := {g | ∀ ε : Γ, ε ≠ 0 → ∃ h ∈ A, w (g - h) < ε ∧ w' (g - h) < ε}
      mul_mem' := by
        intro g1 g2 hg1 hg2 ε hε
        obtain ⟨intermediate_field_witness, hδ1, product_le_c_m_sq_both_le_m⟩ := valuation_multiplication_continuity w g1 g2 hε
        obtain ⟨extended_derivation_on, hδ2, product_le_c_m_sq_one_le_cm⟩ := valuation_multiplication_continuity w' g1 g2 hε
        obtain ⟨h1, m1, a1, g23_has_valuation_one⟩ := hg1 _ (exists_orthogonal_nilpotent_element intermediate_field_witness extended_derivation_on hδ1 hδ2)
        obtain ⟨h2, max_val_second_pair, a2, product_le_exponential⟩ := hg2 _ (exists_orthogonal_nilpotent_element intermediate_field_witness extended_derivation_on hδ1 hδ2)
        exact ⟨h1 * h2, mul_mem m1 max_val_second_pair,
          product_le_c_m_sq_both_le_m h1 h2 (lt_of_lt_of_le a1 (min_le_left _ _)) (lt_of_lt_of_le a2 (min_le_left _ _)),
          product_le_c_m_sq_one_le_cm h1 h2 (lt_of_lt_of_le g23_has_valuation_one (min_le_right _ _)) (lt_of_lt_of_le product_le_exponential (min_le_right _ _))⟩
      one_mem' := by
        intro ε hε
        exact ⟨1, one_mem A, by simp [zero_lt_iff.2 hε]⟩
      add_mem' := by
        intro g1 g2 hg1 hg2 ε hε
        obtain ⟨h1, m1, a1, g23_has_valuation_one⟩ := hg1 _ hε
        obtain ⟨h2, max_val_second_pair, a2, product_le_exponential⟩ := hg2 _ hε
        have e : g1 + g2 - (h1 + h2) = (g1 - h1) + (g2 - h2) := by ring
        exact ⟨h1 + h2, add_mem m1 max_val_second_pair, by rw [e]; exact Valuation.map_add_lt _ a1 a2,
          by rw [e]; exact Valuation.map_add_lt _ g23_has_valuation_one product_le_exponential⟩
      zero_mem' := house_zero_eq_zero_house_function_and_theta_polynomials
      algebraMap_mem' := by
        intro t ε hε
        exact ⟨algebraMap _ F t, IntermediateField.algebraMap_mem A t,
          by simp [zero_lt_iff.2 hε]⟩
      inv_mem' := by
        intro g hg ε hε
        by_cases h0 : g = 0
        · rw [h0, inv_zero]
          exact house_zero_eq_zero_house_function_and_theta_polynomials ε hε
        obtain ⟨intermediate_field_witness, hδ1, product_le_c_m_sq_both_le_m⟩ := valuation_inversion_continuity w h0 hε
        obtain ⟨extended_derivation_on, hδ2, product_le_c_m_sq_one_le_cm⟩ := valuation_inversion_continuity w' h0 hε
        obtain ⟨h, m, a, b⟩ := hg _ (exists_orthogonal_nilpotent_element intermediate_field_witness extended_derivation_on hδ1 hδ2)
        obtain ⟨hh, a'⟩ := product_le_c_m_sq_both_le_m h (lt_of_lt_of_le a (min_le_left _ _))
        exact ⟨h⁻¹, inv_mem m, a', (product_le_c_m_sq_one_le_cm h (lt_of_lt_of_le b (min_le_right _ _))).2⟩ }
  intro g hg
  have hle : IntermediateField.adjoin (PadicAlgCl p) T ≤ S :=
    IntermediateField.adjoin_le_iff.2 (fun g hg => hT g hg)
  exact hle hg

theorem valuation_uniqueness_under_conditions {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : minimal_polynomial_condition_valuation_derivation_framework z c η Φ) {a ρ b σ : PadicAlgCl p} (ha : good_sequence_properties c a ρ) (hb : good_sequence_properties c b σ)
    (hr : ‖ρ‖ = ‖σ‖) (hab : ‖a - b‖ ≤ ‖ρ‖) {w w' : Valuation F Γ} (hw : valuation_conditions_valuation_uniqueness_convergence z η a ρ w)
    (hw' : valuation_conditions_valuation_uniqueness_convergence z η b σ w') : w = w' := by
  have h_delta_bound_4 : ρ ≠ 0 := ha.2.1
  have h_sigma_exists : σ ≠ 0 := hb.2.1
  have h_z_in_analytic : z ∈ (PadicAlgCl p)⟮z⟯ := IntermediateField.mem_adjoin_simple_self _ z
  have hermitian_matrix_eq : algebraMap (PadicAlgCl p) F c / z ∈ (PadicAlgCl p)⟮z⟯ :=
    div_mem (IntermediateField.algebraMap_mem _ c) h_z_in_analytic
  have hA : ∀ h ∈ (PadicAlgCl p)⟮z⟯, w h = w' h := by
    intro h hh
    obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff _ h).1 hh
    rw [map_div₀, map_div₀, valuation_aeval_equality_between_centers hw hw' h_delta_bound_4 h_sigma_exists hr hab r,
      valuation_aeval_equality_between_centers hw hw' h_delta_bound_4 h_sigma_exists hr hab s]
  obtain ⟨l1, l_ne_one, h_eq_image, product_le_c_m_sq_both_le_m⟩ := existence_convergent_iteration_valuation hE ha hw
  obtain ⟨height_2_decomposition, linear_le_tower, surj_witness_2, product_le_c_m_sq_one_le_cm⟩ := existence_convergent_iteration_valuation hE hb hw'
  have hT : ∀ g ∈ ({z, η} : Set F), ∀ ε : Γ, ε ≠ 0 →
      ∃ h ∈ (PadicAlgCl p)⟮z⟯, w (g - h) < ε ∧ w' (g - h) < ε := by
    intro g hg ε hε
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with hg | hg
    · refine ⟨z, h_z_in_analytic, ?_⟩
      rw [hg, sub_self]
      simp [zero_lt_iff.2 hε]
    · rw [hg]
      obtain ⟨height_bound_implications, hN1⟩ := exists_power_of_small_gamma_below_epsilon l_ne_one h_eq_image hε
      obtain ⟨N2, hN2⟩ := exists_power_of_small_gamma_below_epsilon linear_le_tower surj_witness_2 hε
      refine ⟨_, iterate_stays_in_intermediate_field_valuation_uniqueness_convergence _ Φ h_z_in_analytic hermitian_matrix_eq (max height_bound_implications N2), ?_, ?_⟩
      · exact lt_of_le_of_lt ((product_le_c_m_sq_both_le_m _).trans
          (pow_le_pow_right_of_le_one' l_ne_one.le (le_max_left _ _))) hN1
      · exact lt_of_le_of_lt ((product_le_c_m_sq_one_le_cm _).trans
          (pow_le_pow_right_of_le_one' linear_le_tower.le (le_max_right _ _))) hN2
  refine Valuation.ext fun g => ?_
  by_cases hg0 : g = 0
  · simp [hg0]
  have hgmem : g ∈ (PadicAlgCl p)⟮z, η⟯ := by
    rw [hE.gen]
    exact IntermediateField.mem_top
  have hm : min (w g) (w' g) ≠ 0 := by
    rcases min_choice (w g) (w' g) with h | h <;> rw [h]
    · exact (Valuation.ne_zero_iff w).2 hg0
    · exact (Valuation.ne_zero_iff w').2 hg0
  obtain ⟨h, x_minus_base, d1, d2⟩ := adjoin_approximation_extension _ w w' _ hT g hgmem _ hm
  have e1 : w h = w g := Valuation.map_eq_of_sub_lt w
    (by rw [Valuation.map_sub_swap]; exact lt_of_lt_of_le d1 (min_le_left _ _))
  have e2 : w' h = w' g := Valuation.map_eq_of_sub_lt w'
    (by rw [Valuation.map_sub_swap]; exact lt_of_lt_of_le d2 (min_le_right _ _))
  rw [← e1, ← e2, hA h x_minus_base]

def real_to_valuation_embedding (r : ℝ) : Γ :=
  ((Multiplicative.ofAdd (toLex (r, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem real_to_valuation_multiplicative (r s : ℝ) : real_to_valuation_embedding (r + s) = real_to_valuation_embedding r * real_to_valuation_embedding s := by
  unfold real_to_valuation_embedding
  rw [← WithZero.coe_mul, ← ofAdd_add]
  congr 2

theorem real_to_valuation_order_strict (r s : ℝ) : real_to_valuation_embedding r < real_to_valuation_embedding s ↔ r < s := by
  unfold real_to_valuation_embedding
  rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]
  simp

theorem real_to_valuation_order_nonstrict (r s : ℝ) : real_to_valuation_embedding r ≤ real_to_valuation_embedding s ↔ r ≤ s := by
  rw [← not_lt, real_to_valuation_order_strict, not_lt]

theorem real_to_valuation_nonzero (r : ℝ) : real_to_valuation_embedding r ≠ 0 := WithZero.coe_ne_zero

theorem exp_zero_eq_one : real_to_valuation_embedding 0 = 1 := rfl

theorem exp_mul_eq_pow_valuation_uniqueness_convergence (r : ℝ) (n : ℕ) : real_to_valuation_embedding r ^ n = real_to_valuation_embedding (n * r) := by
  induction n with
  | zero => simp [exp_zero_eq_one]
  | succ n ih =>
    rw [pow_succ, ih, ← real_to_valuation_multiplicative]
    congr 1
    push_cast
    ring

theorem value_is_exp_of_log (γ : Γ) (h0 : γ ≠ 0) (h : valuation_int_part γ = 0) : γ = real_to_valuation_embedding (log_cubed_bound γ) := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  unfold valuation_int_part at h
  unfold log_cubed_bound real_to_valuation_embedding
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h ⊢
  congr 1
  have h2 : (ofLex (Multiplicative.toAdd g)).2 = 0 := by omega
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  simp only [toAdd_ofAdd, ofLex_toLex]
  ext
  · rfl
  · exact h2

theorem bounded_above_by_exp (γ : Γ) (h : valuation_int_part γ = 0) : ∃ a : ℝ, γ ≤ real_to_valuation_embedding a := by
  by_cases h0 : γ = 0
  · exact ⟨0, by rw [h0]; exact zero_le⟩
  · exact ⟨log_cubed_bound γ, (value_is_exp_of_log γ h0 h).le⟩

theorem mul_lt_mul_right_val {x y c : Γ} (hc : c ≠ 0) (h : x < y) : x * c < y * c :=
  mul_lt_mul_of_pos_right h (zero_lt_iff.2 hc)

theorem exists_pow_lt_exp (L : Γ) (hL : L < 1) (specialized_chart_implication : valuation_int_part L = 0) (s : ℝ) :
    ∃ n : ℕ, L ^ (n + 1) < real_to_valuation_embedding s := by
  by_cases h0 : L = 0
  · exact ⟨0, by rw [h0, zero_pow (by norm_num)]; exact zero_lt_iff.2 (real_to_valuation_nonzero s)⟩
  have hL' := value_is_exp_of_log L h0 specialized_chart_implication
  have hneg : log_cubed_bound L < 0 := by
    rw [hL', ← exp_zero_eq_one, real_to_valuation_order_strict] at hL
    exact hL
  obtain ⟨n, hn⟩ := exists_nat_gt (s / log_cubed_bound L)
  refine ⟨n, ?_⟩
  rw [hL', exp_mul_eq_pow_valuation_uniqueness_convergence, real_to_valuation_order_strict]
  have h1 : s = s / log_cubed_bound L * log_cubed_bound L := (div_mul_cancel₀ s hneg.ne).symm
  have h2 : (n : ℝ) * log_cubed_bound L < s / log_cubed_bound L * log_cubed_bound L := mul_lt_mul_of_neg_right hn hneg
  push_cast
  linarith

def approximation_subfield {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (specialized_chart_implication : ∀ g, valuation_int_part (w g) = 0) (R : IntermediateField K F) : IntermediateField K F where
  carrier := {g | ∀ s : ℝ, ∃ r ∈ R, w (g - r) < real_to_valuation_embedding s}
  mul_mem' := by
    intro g h hg hh s
    obtain ⟨A1, hA1⟩ := bounded_above_by_exp _ (specialized_chart_implication g)
    obtain ⟨A2, hA2⟩ := bounded_above_by_exp _ (specialized_chart_implication h)
    set A := max A1 A2
    have hgA : w g ≤ real_to_valuation_embedding A := hA1.trans ((real_to_valuation_order_nonstrict _ _).2 (le_max_left _ _))
    have x_minus_base : w h ≤ real_to_valuation_embedding A := hA2.trans ((real_to_valuation_order_nonstrict _ _).2 (le_max_right _ _))
    obtain ⟨r2, h_inv_bound_2, norm_inv_two_real_le_one⟩ := hh (min (s - A) A)
    have h_val_bound_15 : w (h - r2) < real_to_valuation_embedding (s - A) :=
      norm_inv_two_real_le_one.trans_le ((real_to_valuation_order_nonstrict _ _).2 (min_le_left _ _))
    have h_valuation_bound_11 : w (h - r2) < real_to_valuation_embedding A :=
      norm_inv_two_real_le_one.trans_le ((real_to_valuation_order_nonstrict _ _).2 (min_le_right _ _))
    have valuation_bound_18 : w r2 ≤ real_to_valuation_embedding A := by
      have : r2 = h - (h - r2) := by ring
      rw [this]
      exact (Valuation.map_sub _ _ _).trans (max_le x_minus_base h_valuation_bound_11.le)
    obtain ⟨r1, r1_bound, hr1⟩ := hg (s - A)
    refine ⟨r1 * r2, mul_mem r1_bound h_inv_bound_2, ?_⟩
    have e : g * h - r1 * r2 = g * (h - r2) + r2 * (g - r1) := by ring
    have hs : real_to_valuation_embedding A * real_to_valuation_embedding (s - A) = real_to_valuation_embedding s := by
      rw [← real_to_valuation_multiplicative]; congr 1; ring
    rw [e]
    apply Valuation.map_add_lt
    · rw [map_mul]
      calc w g * w (h - r2) ≤ real_to_valuation_embedding A * w (h - r2) := mul_le_mul' hgA le_rfl
        _ = w (h - r2) * real_to_valuation_embedding A := mul_comm _ _
        _ < real_to_valuation_embedding (s - A) * real_to_valuation_embedding A := mul_lt_mul_right_val (real_to_valuation_nonzero _) h_val_bound_15
        _ = real_to_valuation_embedding s := by rw [mul_comm, hs]
    · rw [map_mul]
      calc w r2 * w (g - r1) ≤ real_to_valuation_embedding A * w (g - r1) := mul_le_mul' valuation_bound_18 le_rfl
        _ = w (g - r1) * real_to_valuation_embedding A := mul_comm _ _
        _ < real_to_valuation_embedding (s - A) * real_to_valuation_embedding A := mul_lt_mul_right_val (real_to_valuation_nonzero _) hr1
        _ = real_to_valuation_embedding s := by rw [mul_comm, hs]
  one_mem' := fun s => ⟨1, one_mem _, by
    rw [sub_self, map_zero]; exact zero_lt_iff.2 (real_to_valuation_nonzero s)⟩
  add_mem' := by
    intro g h hg hh s
    obtain ⟨r1, r1_bound, hr1⟩ := hg s
    obtain ⟨r2, h_inv_bound_2, norm_inv_two_real_le_one⟩ := hh s
    refine ⟨r1 + r2, add_mem r1_bound h_inv_bound_2, ?_⟩
    have e : g + h - (r1 + r2) = (g - r1) + (h - r2) := by ring
    rw [e]
    exact Valuation.map_add_lt _ hr1 norm_inv_two_real_le_one
  zero_mem' := fun s => ⟨0, zero_mem _, by
    rw [sub_self, map_zero]; exact zero_lt_iff.2 (real_to_valuation_nonzero s)⟩
  algebraMap_mem' := fun t s => ⟨algebraMap K F t, R.algebraMap_mem t, by
    rw [sub_self, map_zero]; exact zero_lt_iff.2 (real_to_valuation_nonzero s)⟩
  inv_mem' := by
    intro g hg s
    by_cases permuted_u_nonzero : g = 0
    · exact ⟨0, zero_mem _, by
        rw [permuted_u_nonzero, inv_zero, sub_self, map_zero]; exact zero_lt_iff.2 (real_to_valuation_nonzero s)⟩
    have hw0 : w g ≠ 0 := (Valuation.ne_zero_iff _).2 permuted_u_nonzero
    set b := log_cubed_bound (w g)
    have hb : w g = real_to_valuation_embedding b := value_is_exp_of_log _ hw0 (specialized_chart_implication g)
    obtain ⟨r, hrR, hr⟩ := hg (min b (s + b + b))
    have hr1 : w (g - r) < w g := by
      rw [hb]; exact hr.trans_le ((real_to_valuation_order_nonstrict _ _).2 (min_le_left _ _))
    have norm_inv_two_real_le_one : w (r - g) < real_to_valuation_embedding (s + b + b) := by
      rw [Valuation.map_sub_swap]
      exact hr.trans_le ((real_to_valuation_order_nonstrict _ _).2 (min_le_right _ _))
    have hrw : w r = w g := Valuation.map_eq_of_sub_lt _ (by rw [Valuation.map_sub_swap]; exact hr1)
    have sum_three_permuted_u_equals_one : r ≠ 0 := by
      intro h0; rw [h0, map_zero] at hrw; exact hw0 hrw.symm
    refine ⟨r⁻¹, inv_mem hrR, ?_⟩
    have e : g⁻¹ - r⁻¹ = (r - g) * (g⁻¹ * r⁻¹) := by field_simp
    have hinv : (real_to_valuation_embedding b)⁻¹ = real_to_valuation_embedding (-b) := by
      apply inv_eq_of_mul_eq_one_right
      rw [← real_to_valuation_multiplicative, add_neg_cancel, exp_zero_eq_one]
    have boolean_component_weight : w (g⁻¹ * r⁻¹) = real_to_valuation_embedding (-b - b) := by
      rw [map_mul, map_inv₀, map_inv₀, hrw, hb, hinv, ← real_to_valuation_multiplicative]
      exact congrArg _ (by ring)
    rw [e, map_mul, boolean_component_weight]
    calc w (r - g) * real_to_valuation_embedding (-b - b) < real_to_valuation_embedding (s + b + b) * real_to_valuation_embedding (-b - b) :=
          mul_lt_mul_right_val (real_to_valuation_nonzero _) norm_inv_two_real_le_one
      _ = real_to_valuation_embedding s := by rw [← real_to_valuation_multiplicative]; congr 1; ring

theorem pow_sub_pow_bound {F : Type} [Field F] (w : Valuation F Γ) {L : Γ} (X Y : F)
    (hX : w X ≤ L) (hY : w Y ≤ L) (k : ℕ) : w (X ^ (k + 1) - Y ^ (k + 1)) ≤ w (X - Y) * L ^ k := by
  rw [← (Commute.all X Y).geom_sum₂_mul, map_mul, mul_comm]
  apply mul_le_mul' le_rfl
  apply Valuation.map_sum_le
  intro i hi
  rw [Finset.mem_range] at hi
  rw [map_mul, map_pow, map_pow]
  calc w X ^ i * w Y ^ (k + 1 - 1 - i) ≤ L ^ i * L ^ (k + 1 - 1 - i) :=
        mul_le_mul' (pow_le_pow_left' hX i) (pow_le_pow_left' hY _)
    _ = L ^ k := by rw [← pow_add]; congr 1; omega

theorem pow_le_one_2 {L x : Γ} (hL : L ≤ 1) (hx : x ≤ L) {n : ℕ} (hn : n ≠ 0) : x ^ n ≤ L := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [pow_succ]
  calc x ^ m * x ≤ 1 * L := mul_le_mul' (pow_le_one' (hx.trans hL) m) hx
    _ = L := one_mul L

theorem monomial_diff_bound {F : Type} [Field F] (w : Valuation F Γ) {L : Γ} (hL : L ≤ 1)
    (κ a b X Y : F) (i j k : ℕ) (hκ : w κ ≤ 1) (ha : w a ≤ L) (hb : w b ≤ L) (hX : w X ≤ L)
    (hY : w Y ≤ L) (hc : i ≠ 0 ∨ j ≠ 0 ∨ k ≠ 1 ∨ w κ ≤ L) :
    w (κ * a ^ i * b ^ j * (X ^ k - Y ^ k)) ≤ L * w (X - Y) := by
  cases k with
  | zero => simp
  | succ k =>
    have key : w κ * w a ^ i * w b ^ j * L ^ k ≤ L := by
      have h1 : w a ^ i ≤ 1 := pow_le_one' (ha.trans hL) i
      have h2 : w b ^ j ≤ 1 := pow_le_one' (hb.trans hL) j
      have h3 : L ^ k ≤ 1 := pow_le_one' hL k
      rcases hc with hi | hj | hk | hκ'
      · calc w κ * w a ^ i * w b ^ j * L ^ k ≤ 1 * L * 1 * 1 :=
              mul_le_mul' (mul_le_mul' (mul_le_mul' hκ (pow_le_one_2 hL ha hi)) h2) h3
          _ = L := by simp
      · calc w κ * w a ^ i * w b ^ j * L ^ k ≤ 1 * 1 * L * 1 :=
              mul_le_mul' (mul_le_mul' (mul_le_mul' hκ h1) (pow_le_one_2 hL hb hj)) h3
          _ = L := by simp
      · have transition_matrix_existence : k ≠ 0 := by omega
        calc w κ * w a ^ i * w b    ^ j * L ^ k ≤ 1 * 1 * 1 * L :=
              mul_le_mul' (mul_le_mul' (mul_le_mul' hκ h1) h2) (pow_le_one_2 hL le_rfl transition_matrix_existence)
          _ = L := by simp
      · calc w κ * w a ^ i * w b ^ j * L ^ k ≤ L * 1 * 1 * 1 :=
              mul_le_mul' (mul_le_mul' (mul_le_mul' hκ' h1) h2) h3
          _ = L := by simp
    rw [map_mul, map_mul, map_mul, map_pow, map_pow]
    calc w κ * w a ^ i * w b ^ j * w (X ^ (k + 1) - Y ^ (k + 1))
        ≤ w κ * w a ^ i * w b ^ j * (w (X - Y) * L ^ k) :=
          mul_le_mul' le_rfl (pow_sub_pow_bound w X Y hX hY k)
      _ = (w κ * w a ^ i * w b ^ j * L ^ k) * w (X - Y) := by ac_rfl
      _ ≤ L * w (X - Y) := mul_le_mul' key le_rfl

theorem mv_poly_eval_diff_bound {R F : Type} [CommRing R] [Field F] [Algebra R F] (w : Valuation F Γ)
    {L : Γ} (hL : L ≤ 1) (Φ : MvPolynomial (Fin 3) R)
    (h_deg : ∀ m, w (algebraMap R F (Φ.coeff m)) ≤ 1)
    (h1 : w (algebraMap R F (Φ.coeff (Finsupp.single 2 1))) ≤ L) (z c' X Y : F) (hz : w z ≤ L)
    (hc : w c' ≤ L) (hX : w X ≤ L) (hY : w Y ≤ L) :
    w (MvPolynomial.aeval ![z, c', X] Φ - MvPolynomial.aeval ![z, c', Y] Φ) ≤ L * w (X - Y) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
    MvPolynomial.eval₂_eq', ← Finset.sum_sub_distrib]
  apply Valuation.map_sum_le
  intro d _
  have e : algebraMap R F (Φ.coeff d) * (∏ i, ![z, c', X] i ^ d i) -
      algebraMap R F (Φ.coeff d) * (∏ i, ![z, c', Y] i ^ d i) =
      algebraMap R F (Φ.coeff d) * z ^ d 0 * c' ^ d 1 * (X ^ d 2 - Y ^ d 2) := by
    simp [Fin.prod_univ_three]; ring
  rw [e]
  apply monomial_diff_bound w hL _ _ _ _ _ _ _ _ (h_deg d) hz hc hX hY
  by_cases h0 : d 0 ≠ 0
  · exact Or.inl h0
  by_cases h_coeff_eq_9 : d 1 ≠ 0
  · exact Or.inr (Or.inl h_coeff_eq_9)
  by_cases h2 : d 2 ≠ 1
  · exact Or.inr (Or.inr (Or.inl h2))
  push Not at h0 h_coeff_eq_9 h2
  have hd : d = Finsupp.single 2 1 := by
    ext i
    fin_cases i <;> simp [h0, h_coeff_eq_9, h2]
  exact Or.inr (Or.inr (Or.inr (hd ▸ h1)))

theorem dense_rational_approximation {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : minimal_polynomial_condition_valuation_derivation_framework z c η Φ) {a ρ : PadicAlgCl p} (ha : good_sequence_properties c a ρ) {w : Valuation F Γ}
    (hw : valuation_conditions_valuation_uniqueness_convergence z η a ρ w) : ∀ g (t : PadicAlgCl p), t ≠ 0 → ∃ P Q : (PadicAlgCl p)[X],
      w (g - aeval z P / aeval z Q) < w (algebraMap _ F t) := by
  intro g t ht
  obtain ⟨specialized_chart_implication, hnorm, height_one_integral_cond, hη⟩ := hw
  have kernel_nonzero_3 : ∀ s : PadicAlgCl p, s ≠ 0 → w (algebraMap _ F s) ≠ 0 := fun s hs =>
    (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 hs)
  have complex_sign_to_zmod2 : ∀ s : PadicAlgCl p, s ≠ 0 →
      w (algebraMap _ F s) = real_to_valuation_embedding (Real.log ‖s‖) := by
    intro s hs
    rw [value_is_exp_of_log _ (kernel_nonzero_3 s hs) (specialized_chart_implication _), hnorm]
  have hmono : ∀ s u : PadicAlgCl p, ‖s‖ < ‖u‖ →
      w (algebraMap _ F s) < w (algebraMap _ F u) := by
    intro s u h
    have hu : u ≠ 0 := norm_pos_iff.mp ((norm_nonneg s).trans_lt h)
    by_cases hs : s = 0
    · rw [hs, map_zero, map_zero]; exact zero_lt_iff.2 (kernel_nonzero_3 u hu)
    rw [complex_sign_to_zmod2 s hs, complex_sign_to_zmod2 u hu, real_to_valuation_order_strict]
    exact Real.log_lt_log (norm_pos_iff.mpr hs) h
  have padic_val_bound : ∀ s : PadicAlgCl p, ‖s‖ ≤ 1 → w (algebraMap _ F s) ≤ 1 := by
    intro s h
    by_cases hs : s = 0
    · rw [hs, map_zero, map_zero]; exact zero_le
    rw [complex_sign_to_zmod2 s hs, ← exp_zero_eq_one, real_to_valuation_order_nonstrict]
    exact Real.log_nonpos (norm_nonneg _) h
  have h_valuation_bound_10 : ∀ s : PadicAlgCl p, ‖s‖ < 1 → w (algebraMap _ F s) < 1 := by
    intro s h
    have := hmono s 1 (by rwa [norm_one])
    rwa [map_one, map_one] at this
  have imaginary_part_inequality : ‖a‖ < 1 := by
    rcases ha.1 with h | h
    · exact h.1
    · rw [h, norm_zero]; exact one_pos
  have h_delta_bound_4 : ρ ≠ 0 := ha.2.1
  have h_comp_eq_rho : algebraMap (PadicAlgCl p) F ρ ≠ 0 := (_root_.map_ne_zero _).2 h_delta_bound_4
  have jac_det_field : w ((z - algebraMap _ F a) / algebraMap _ F ρ) = 1 := by
    have := height_one_integral_cond Polynomial.X
    rw [aeval_X, support_X, Finset.sup_singleton, coeff_X_one, map_one, map_one] at this
    exact this
  have hzeq : z = algebraMap _ F ρ * ((z - algebraMap _ F a) / algebraMap _ F ρ) +
      algebraMap _ F a := by
    field_simp; ring
  have coordinate_satisfies_H : w z < 1 := by
    rw [hzeq]
    apply Valuation.map_add_lt
    · rw [map_mul, jac_det_field, mul_one]; exact h_valuation_bound_10 _ ha.2.2.1
    · exact h_valuation_bound_10 _ imaginary_part_inequality
  have hzρ : z = z / algebraMap _ F ρ * algebraMap _ F ρ := by field_simp
  have hP := height_one_integral_cond (Polynomial.X + Polynomial.C (a / ρ))
  have homogeneous_form_eval_diophantine_approximation_main_2 : aeval ((z - algebraMap _ F a) / algebraMap _ F ρ)
      (Polynomial.X + Polynomial.C (a / ρ)) = z / algebraMap _ F ρ := by
    rw [map_add, aeval_X, aeval_C, map_div₀]; field_simp; ring
  rw [homogeneous_form_eval_diophantine_approximation_main_2] at hP
  have hb1 : 1 ≤ w (z / algebraMap _ F ρ) := by
    have h_pair_in_s : 1 ∈ (Polynomial.X + Polynomial.C (a / ρ)).support := by
      rw [Polynomial.mem_support_iff]; simp
    have := Finset.le_sup
      (f := fun n => w (algebraMap _ F ((Polynomial.X + Polynomial.C (a / ρ)).coeff n))) h_pair_in_s
    rw [← hP] at this
    simpa using this
  have h_w_le_2 : w (algebraMap _ F a) ≤ w z := by
    by_cases ha0 : a = 0
    · rw [ha0, map_zero, map_zero]; exact zero_le
    have h_in_hyp : 0 ∈ (Polynomial.X + Polynomial.C (a / ρ)).support := by
      rw [Polynomial.mem_support_iff]; simp [ha0, h_delta_bound_4]
    have corollary_Q := Finset.le_sup
      (f := fun n => w (algebraMap _ F ((Polynomial.X + Polynomial.C (a / ρ)).coeff n))) h_in_hyp
    rw [← hP] at corollary_Q
    simp only [coeff_add, coeff_X_zero, coeff_C_zero, zero_add] at corollary_Q
    calc w (algebraMap _ F a) = w (algebraMap _ F (a / ρ)) * w (algebraMap _ F ρ) := by
          rw [← map_mul, ← map_mul, div_mul_cancel₀ _ h_delta_bound_4]
      _ ≤ w (z / algebraMap _ F ρ) * w (algebraMap _ F ρ) := mul_le_mul' corollary_Q le_rfl
      _ = w z := by rw [← map_mul, ← hzρ]
  have h_w_le_wz : w (algebraMap _ F ρ) ≤ w z := by
    calc w (algebraMap _ F ρ) = 1 * w (algebraMap _ F ρ) := (one_mul _).symm
      _ ≤ w (z / algebraMap _ F ρ) * w (algebraMap _ F ρ) := mul_le_mul' hb1 le_rfl
      _ = w z := by rw [← map_mul, ← hzρ]
  have hc' : w (algebraMap _ F c / z) < 1 := by
    have hcz : w (algebraMap _ F c) < w z := by
      rcases lt_max_iff.1 ha.2.2.2 with h | h
      · exact (hmono _ _ h).trans_le h_w_le_2
      · exact (hmono _ _ h).trans_le h_w_le_wz
    have norm_nonneg_z : z ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hcz
      exact (not_lt.2 zero_le) hcz
    by_contra independent_on_Z
    have upper_tail_sup_bound : 1 ≤ w (algebraMap _ F c / z) := not_lt.1 independent_on_Z
    have : w z ≤ w (algebraMap _ F c) := by
      calc w z = 1 * w z := (one_mul _).symm
        _ ≤ w (algebraMap _ F c / z) * w z := mul_le_mul' upper_tail_sup_bound le_rfl
        _ = w (algebraMap _ F c) := by rw [← map_mul, div_mul_cancel₀ _ norm_nonneg_z]
    exact (not_lt.2 this) hcz
  have h_deriv_on_ratfunc : ∀ x y : F, ∃ u, max (w x) (w y) = w u := fun x y => by
    rcases max_choice (w x) (w y) with h | h
    exacts [⟨x, h⟩, ⟨y, h⟩]
  obtain ⟨u1, hu1⟩ := h_deriv_on_ratfunc z (algebraMap _ F c / z)
  obtain ⟨primrec_snd_unpair, hu2⟩ := h_deriv_on_ratfunc η (algebraMap _ F (Φ.coeff (Finsupp.single 2 1)))
  obtain ⟨u, hu⟩ := h_deriv_on_ratfunc u1 primrec_snd_unpair
  set L := max (max (w z) (w (algebraMap _ F c / z)))
    (max (w η) (w (algebraMap _ F (Φ.coeff (Finsupp.single 2 1))))) with hessian_def
  have complexification_tensor_lift : L < 1 := max_lt (max_lt coordinate_satisfies_H hc') (max_lt hη (h_valuation_bound_10 _ hE.one))
  have valuation_zero_x : valuation_int_part L = 0 := by rw [hessian_def, hu1, hu2, hu]; exact specialized_chart_implication u
  have h_valuation_comap : L ≤ 1 := complexification_tensor_lift.le
  have z_not_in_lattice : w z ≤ L := le_trans (le_max_left _ _) (le_max_left _ _)
  have supported_by_k : w (algebraMap _ F c / z) ≤ L := le_trans (le_max_right _ _) (le_max_left _ _)
  have t_inv_sq_le : w η ≤ L := le_trans (le_max_left _ _) (le_max_right _ _)
  have alg_map_compat : w (algebraMap _ F (Φ.coeff (Finsupp.single 2 1))) ≤ L :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have h_deg : ∀ m, w (algebraMap _ F (Φ.coeff m)) ≤ 1 := fun m => padic_val_bound _ (hE.int m)
  let f : F → F := fun X => MvPolynomial.aeval ![z, algebraMap _ F c / z, X] Φ
  let x : ℕ → F := fun n => f^[n] 0
  have hxs : ∀ n, x (n + 1) = f (x n) := fun n => Function.iterate_succ_apply' f n 0
  have hx0 : x 0 = 0 := rfl
  have bounded_integral_power_and_root : f η = η := hE.root.symm
  have hx : ∀ n, w (η - x n) ≤ L ^ (n + 1) := by
    intro n
    induction n with
    | zero => simpa [hx0] using t_inv_sq_le
    | succ n ih =>
      have hxn : w (x n) ≤ L := by
        have e : x n = η - (η - x n) := by ring
        rw [e]
        exact (Valuation.map_sub _ _ _).trans
          (max_le t_inv_sq_le (ih.trans (pow_le_one_2 h_valuation_comap le_rfl (Nat.succ_ne_zero n))))
      rw [hxs]
      calc w (η - f (x n)) = w (f η - f (x n)) := by rw [bounded_integral_power_and_root]
        _ ≤ L * w (η - x n) :=
          mv_poly_eval_diff_bound w h_valuation_comap Φ h_deg alg_map_compat z _ η (x n) z_not_in_lattice supported_by_k t_inv_sq_le hxn
        _ ≤ L * L ^ (n + 1) := mul_le_mul' le_rfl ih
        _ = L ^ (n + 1 + 1) := by rw [pow_succ' L (n + 1)]
  have hxR : ∀ n, x n ∈ (PadicAlgCl p)⟮z⟯ := by
    intro n
    induction n with
    | zero => rw [hx0]; exact zero_mem _
    | succ n ih =>
      rw [hxs]
      have hsub : Algebra.adjoin (PadicAlgCl p) (Set.range ![z, algebraMap _ F c / z, x n]) ≤
          ((PadicAlgCl p)⟮z⟯).toSubalgebra := by
        rw [Algebra.adjoin_le_iff]
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact mem_adjoin_simple_self _ z
        · show _ ∈ (PadicAlgCl p)⟮z⟯
          exact div_mem (IntermediateField.algebraMap_mem _ c) (mem_adjoin_simple_self _ z)
        · exact ih
      exact hsub (by rw [← MvPolynomial.aeval_range]; exact ⟨Φ, rfl⟩)
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : (PadicAlgCl p)⟮z, η⟯ ≤ approximation_subfield w specialized_chart_implication (PadicAlgCl p)⟮z⟯ := by
    rw [adjoin_le_iff]
    intro y hy
    rcases hy with rfl | hy
    · show ∀ s : ℝ, ∃ r ∈ (PadicAlgCl p)⟮y⟯, w (y - r) < real_to_valuation_embedding s
      intro s
      exact ⟨y, mem_adjoin_simple_self _ y, by
        rw [sub_self, map_zero]; exact zero_lt_iff.2 (real_to_valuation_nonzero s)⟩
    · rw [Set.mem_singleton_iff] at hy
      rw [hy]
      show ∀ s : ℝ, ∃ r ∈ (PadicAlgCl p)⟮z⟯, w (η - r) < real_to_valuation_embedding s
      intro s
      obtain ⟨n, hn⟩ := exists_pow_lt_exp L complexification_tensor_lift valuation_zero_x s
      exact ⟨x n, hxR n, (hx n).trans_lt hn⟩
  have hg : g ∈ approximation_subfield w specialized_chart_implication (PadicAlgCl p)⟮z⟯ :=
    nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat (by rw [hE.gen]; exact IntermediateField.mem_top)
  obtain ⟨r, hrR, hr⟩ := (show ∀ s : ℝ, ∃ r ∈ (PadicAlgCl p)⟮z⟯, w (g - r) < real_to_valuation_embedding s
    from hg) (Real.log ‖t‖)
  obtain ⟨P, Q, hPQ⟩ := (mem_adjoin_simple_iff _ r).1 hrR
  refine ⟨P, Q, ?_⟩
  rw [← hPQ, complex_sign_to_zmod2 t ht]
  exact hr

theorem log_fst_of_lex (a : Multiplicative (ℝ ×ₗ ℤ)) :
    log_cubed_bound (a : Γ) = (ofLex (Multiplicative.toAdd a)).1 := by
  simp [log_cubed_bound]

theorem log_snd_of_lex (a : Multiplicative (ℝ ×ₗ ℤ)) :
    valuation_int_part (a : Γ) = -(ofLex (Multiplicative.toAdd a)).2 := by
  simp [valuation_int_part]

theorem log_mul_additive_valuation_uniqueness_convergence {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : log_cubed_bound (x * y) = log_cubed_bound x + log_cubed_bound y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul, log_fst_of_lex, log_fst_of_lex, log_fst_of_lex]
  rfl

theorem log_strictly_monotone {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : log_cubed_bound x < log_cubed_bound y) : x < y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [log_fst_of_lex, log_fst_of_lex] at h
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff]
  exact Or.inl h

theorem valuation_le_of_log_eq_and_log_le {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (ho : valuation_int_part x = valuation_int_part y)
    (h : log_cubed_bound x ≤ log_cubed_bound y) : x ≤ y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [log_fst_of_lex, log_fst_of_lex] at h
  rw [log_snd_of_lex, log_snd_of_lex, neg_inj] at ho
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  rcases h.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, ho.le⟩

theorem valuation_neg_log_of_lt_one {x : Γ} (hx : x ≠ 0) (ho : valuation_int_part x = 0) (h : x < 1) : log_cubed_bound x < 0 := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rw [log_fst_of_lex]
  rw [log_snd_of_lex, neg_eq_zero] at ho
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff] at h
  rcases h with h | ⟨_, h⟩
  · simpa using h
  · simp [ho] at h

theorem valuation_one_eq_zero_valuation_uniqueness_convergence : log_cubed_bound (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, log_fst_of_lex]; rfl

theorem valuation_pow_eq_nsmul {x : Γ} (hx : x ≠ 0) (n : ℕ) : log_cubed_bound (x ^ n) = n * log_cubed_bound x := by
  induction n with
  | zero => simp [valuation_one_eq_zero_valuation_uniqueness_convergence]
  | succ n ih => rw [pow_succ, log_mul_additive_valuation_uniqueness_convergence (pow_ne_zero _ hx) hx, ih]; push_cast; ring

theorem exists_pow_mul_lt_of_neg_log {lam : Γ} (h_last_bound : lam ≠ 0) (hl : log_cubed_bound lam < 0) (M : Γ) {γ : Γ} (hγ : γ ≠ 0) :
    ∃ N : ℕ, lam ^ N * M < γ := by
  by_cases hM : M = 0
  · exact ⟨0, by rw [hM, mul_zero]; exact zero_lt_iff.mpr hγ⟩
  obtain ⟨N, hN⟩ := exists_nat_gt ((log_cubed_bound γ - log_cubed_bound M) / log_cubed_bound lam)
  refine ⟨N, log_strictly_monotone (mul_ne_zero (pow_ne_zero _ h_last_bound) hM) hγ ?_⟩
  rw [log_mul_additive_valuation_uniqueness_convergence (pow_ne_zero _ h_last_bound) hM, valuation_pow_eq_nsmul h_last_bound]
  have := (div_lt_iff_of_neg hl).mp hN
  linarith

theorem valuation_mono_of_norm_le {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {w : Valuation F Γ} (h0 : ∀ g, valuation_int_part (w g) = 0)
    (h1 : ∀ t : PadicAlgCl p, log_cubed_bound (w (algebraMap _ F t)) = Real.log ‖t‖) {s t : PadicAlgCl p}
    (h : ‖s‖ ≤ ‖t‖) : w (algebraMap _ F s) ≤ w (algebraMap _ F t) := by
  by_cases hs : s = 0
  · simp [hs]
  have ht : t ≠ 0 := by
    rintro rfl
    exact hs (norm_le_zero_iff.mp (by simpa using h))
  apply valuation_le_of_log_eq_and_log_le ((Valuation.ne_zero_iff w).mpr ((_root_.map_ne_zero _).mpr hs))
    ((Valuation.ne_zero_iff w).mpr ((_root_.map_ne_zero _).mpr ht)) (by rw [h0, h0])
  rw [h1, h1]
  exact Real.log_le_log (norm_pos_iff.mpr hs) h

theorem valuation_strict_mono_of_norm_lt {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {w : Valuation F Γ}
    (h1 : ∀ t : PadicAlgCl p, log_cubed_bound (w (algebraMap _ F t)) = Real.log ‖t‖) {s t : PadicAlgCl p}
    (h : ‖s‖ < ‖t‖) : w (algebraMap _ F s) < w (algebraMap _ F t) := by
  have ht : t ≠ 0 := by
    rintro rfl
    simp at h
    exact absurd h (not_lt.mpr (norm_nonneg s))
  by_cases hs : s = 0
  · rw [hs, map_zero, map_zero]
    exact zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr ((_root_.map_ne_zero _).mpr ht))
  apply log_strictly_monotone ((Valuation.ne_zero_iff w).mpr ((_root_.map_ne_zero _).mpr hs))
    ((Valuation.ne_zero_iff w).mpr ((_root_.map_ne_zero _).mpr ht))
  rw [h1, h1]
  exact Real.log_lt_log (norm_pos_iff.mpr hs) h

theorem valuation_nat_cast_le_one_valuation_uniqueness_convergence {F : Type} [Field F] (v : Valuation F Γ) (n : ℕ) : v (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih => push_cast; exact (v.map_add _ _).trans (max_le ih v.map_one.le)

theorem derivation_aeval_mul_rho_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z η : F} {a ρ : PadicAlgCl p} {w : Valuation F Γ} (hρ : ρ ≠ 0) (hw : valuation_conditions_valuation_uniqueness_convergence z η a ρ w)
    (D : Derivation (PadicAlgCl p) F F) (P : (PadicAlgCl p)[X]) :
    w (D (aeval z P) * algebraMap _ F ρ) ≤ w (aeval z P) * w (D z) := by
  have h_one_le_rho : algebraMap (PadicAlgCl p) F ρ ≠ 0 := (_root_.map_ne_zero _).mpr hρ
  set T := (z - algebraMap _ F a) / algebraMap _ F ρ with hT
  have hz : aeval T (C ρ * X + C a) = z := by
    simp only [map_add, map_mul, aeval_C, aeval_X, hT]
    field_simp
    ring
  set P' := P.comp (C ρ * X + C a)
  have hP : aeval z P = aeval T P' := by rw [aeval_comp, hz]
  have h_d_in_adjoin : D T * algebraMap _ F ρ = D z := by
    have e : T = algebraMap _ F ρ⁻¹ * (z - algebraMap _ F a) := by
      rw [hT, map_inv₀, div_eq_inv_mul]
    rw [e, ← Algebra.smul_def, D.map_smul, Algebra.smul_def, map_sub, D.map_algebraMap, sub_zero,
      map_inv₀, mul_comm, ← mul_assoc, mul_inv_cancel₀ h_one_le_rho, one_mul]
  rw [hP, D.map_aeval, smul_eq_mul, mul_assoc, h_d_in_adjoin, map_mul]
  gcongr
  rw [hw.2.2.1, hw.2.2.1]
  apply Finset.sup_le
  intro n _
  rw [coeff_derivative]
  calc w (algebraMap _ F (P'.coeff (n + 1) * (n + 1)))
      = w (algebraMap _ F (P'.coeff (n + 1))) * w ((n + 1 : ℕ) : F) := by
        rw [map_mul, map_mul]; push_cast; rfl
    _ ≤ w (algebraMap _ F (P'.coeff (n + 1))) * 1 := by gcongr; exact valuation_nat_cast_le_one_valuation_uniqueness_convergence w _
    _ = w (algebraMap _ F (P'.coeff (n + 1))) := mul_one _
    _ ≤ _ := by
        by_cases hc : P'.coeff (n + 1) = 0
        · simp [hc]
        · exact Finset.le_sup (f := fun n => w (algebraMap _ F (P'.coeff n)))
            (mem_support_iff.mpr hc)

theorem derivation_div_bound {K F : Type} [Field K] [Field F] [Algebra K F] {w : Valuation F Γ}
    (D : Derivation K F F) (s : F) (d : Γ) {A B : F}
    (hA : w (D A * s) ≤ w A * d) (hB : w (D B * s) ≤ w B * d) :
    w (D (A / B) * s) ≤ w (A / B) * d := by
  by_cases hB0 : B = 0
  · simp [hB0]
  have hwB : w B ≠ 0 := (Valuation.ne_zero_iff w).mpr hB0
  have e : D (A / B) * s = B⁻¹ ^ 2 * (B * (D A * s) - A * (D B * s)) := by
    rw [D.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
  have h2 : w (B * (D A * s) - A * (D B * s)) ≤ w B * (w A * d) := by
    refine (w.map_sub _ _).trans (max_le ?_ ?_)
    · rw [map_mul]; exact mul_le_mul_right hA _
    · rw [map_mul]
      calc w A * w (D B * s) ≤ w A * (w B * d) := mul_le_mul_right hB _
        _ = w B * (w A * d) := mul_left_comm _ _ _
  rw [e, map_mul, map_pow, map_div₀, map_inv₀]
  calc (w B)⁻¹ ^ 2 * w (B * (D A * s) - A * (D B * s))
      ≤ (w B)⁻¹ ^ 2 * (w B * (w A * d)) := mul_le_mul_right h2 _
    _ = w A / w B * d := by
        rw [pow_two, mul_assoc, ← mul_assoc (w B)⁻¹ (w B), inv_mul_cancel₀ hwB, one_mul,
          div_eq_mul_inv]
        ac_rfl

theorem derivation_adjoin_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z η : F} {a ρ : PadicAlgCl p} {w : Valuation F Γ} (hρ : ρ ≠ 0) (hw : valuation_conditions_valuation_uniqueness_convergence z η a ρ w)
    (D : Derivation (PadicAlgCl p) F F) :
    ∀ r ∈ IntermediateField.adjoin (PadicAlgCl p) {z},
      w (D r * algebraMap _ F ρ) ≤ w r * w (D z) := by
  intro r hr
  obtain ⟨P, Q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff _ r).mp hr
  exact derivation_div_bound D _ _ (derivation_aeval_mul_rho_bound hρ hw D P) (derivation_aeval_mul_rho_bound hρ hw D Q)

theorem valuation_conditions_from {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z η : F} {c a ρ : PadicAlgCl p} {w : Valuation F Γ} (ha : good_sequence_properties c a ρ)
    (hw : valuation_conditions_valuation_uniqueness_convergence z η a ρ w) :
    w z < 1 ∧ w (algebraMap _ F c / z) < 1 ∧ w z ≠ 0 := by
  obtain ⟨_, h1, hg, -⟩ := hw
  obtain ⟨haI, hρ, rho_cont_diff, hc⟩ := ha
  have h_one_le_rho : algebraMap (PadicAlgCl p) F ρ ≠ 0 := (_root_.map_ne_zero _).mpr hρ
  set T := (z - algebraMap _ F a) / algebraMap _ F ρ with hT
  have hypothesis_z : z = algebraMap _ F a + algebraMap _ F ρ * T := by rw [hT]; field_simp; ring
  have analytic_approx : w T = 1 := by simpa [support_X] using hg X
  have imaginary_part_inequality : ‖a‖ < 1 := by
    rcases haI with h | h
    · exact h.1
    · rw [h, norm_zero]; exact one_pos
  have period_matrix_col0 : ∀ t : PadicAlgCl p, ‖t‖ < 1 → w (algebraMap _ F t) < 1 := fun t ht => by
    simpa using valuation_strict_mono_of_norm_lt h1 (t := 1) (by simpa using ht)
  have hzρ : w (algebraMap _ F ρ) ≤ w z := by
    have e : z = algebraMap _ F ρ * aeval T (X + C (a / ρ)) := by
      simp only [map_add, aeval_X, aeval_C, map_div₀]; rw [hT]; field_simp; ring
    rw [e, map_mul]
    apply le_mul_of_one_le_right'
    rw [hg]
    have hm : 1 ∈ (X + C (a / ρ)).support := by rw [Polynomial.mem_support_iff]; simp [coeff_X]
    calc (1 : Γ) = w (algebraMap _ F ((X + C (a / ρ)).coeff 1)) := by simp [coeff_X]
      _ ≤ _ := Finset.le_sup (f := fun n => w (algebraMap _ F ((X + C (a / ρ)).coeff n))) hm
  have hza : w (algebraMap _ F a) ≤ w z := by
    by_cases ha0 : a = 0
    · simp [ha0]
    have ha' : algebraMap (PadicAlgCl p) F a ≠ 0 := (_root_.map_ne_zero _).mpr ha0
    have e : z = algebraMap _ F a * aeval T (C (ρ / a) * X + 1) := by
      simp only [map_add, map_mul, aeval_X, aeval_C, map_div₀, map_one]; rw [hT]; field_simp; ring
    rw [e, map_mul]
    apply le_mul_of_one_le_right'
    rw [hg]
    have hm : 0 ∈ (C (ρ / a) * X + 1).support := by rw [Polynomial.mem_support_iff]; simp
    calc (1 : Γ) = w (algebraMap _ F ((C (ρ / a) * X + 1).coeff 0)) := by simp
      _ ≤ _ := Finset.le_sup (f := fun n => w (algebraMap _ F ((C (ρ / a) * X + 1).coeff n))) hm
  have norm_nonneg_z : w z ≠ 0 := by
    intro h0
    have := hzρ
    rw [h0, le_zero_iff, Valuation.zero_iff] at this
    exact h_one_le_rho this
  refine ⟨?_, ?_, norm_nonneg_z⟩
  · rw [hypothesis_z]
    refine lt_of_le_of_lt (w.map_add _ _) (max_lt (period_matrix_col0 a imaginary_part_inequality) ?_)
    rw [map_mul, analytic_approx, mul_one]; exact period_matrix_col0 ρ rho_cont_diff
  · rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr norm_nonneg_z)]
    rcases le_total ‖a‖ ‖ρ‖ with h | h
    · rw [max_eq_right h] at hc; exact lt_of_lt_of_le (valuation_strict_mono_of_norm_lt h1 hc) hzρ
    · rw [max_eq_left h] at hc; exact lt_of_lt_of_le (valuation_strict_mono_of_norm_lt h1 hc) hza

theorem valuation_pow_sub_pow_bound {F : Type} [Field F] (v : Valuation F Γ) {x y : F} {lam : Γ}
    (hx : v x ≤ lam) (hy : v y ≤ lam) (n : ℕ) :
    v (x ^ n - y ^ n) ≤ v (x - y) * lam ^ (n - 1) := by
  rw [← geom_sum₂_mul, map_mul, mul_comm]
  apply mul_le_mul_right _ _
  apply v.map_sum_le
  intro i hi
  rw [map_mul, map_pow, map_pow]
  have hi' : i ≤ n - 1 := by simp at hi; omega
  calc v x ^ i * v y ^ (n - 1 - i) ≤ lam ^ i * lam ^ (n - 1 - i) :=
        mul_le_mul' (pow_le_pow_left' hx i) (pow_le_pow_left' hy _)
    _ = lam ^ (n - 1) := by rw [← pow_add]; congr 1; omega

theorem derivation_pow_diff_valuation_bound {K F : Type} [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)
    (D : Derivation K F F) {α N x y : F} {lam M : Γ} (k : ℕ) (hl : lam ≤ 1)
    (hα : v α ≤ 1) (adjoin_decomp_result : D α = 0) (hN : v N ≤ 1) (hDN : v (D N) ≤ M) (hx : v x ≤ lam)
    (hy : v y ≤ lam) (h_d_eq_eval : v (D y) ≤ M) (h1 : k = 1 → v (α * N) ≤ lam) :
    v (α * N * (x ^ k - y ^ k)) ≤ lam * v (x - y) ∧
    v (D (α * N * (x ^ k - y ^ k))) ≤ max (lam * v (D x - D y)) (v (x - y) * M) := by
  have hD : ∀ W, D (α * N * W) = α * N * D W + α * W * D N := by
    intro W; rw [D.leibniz, D.leibniz, adjoin_decomp_result]; simp only [smul_eq_mul]; ring
  have alpha_le_n : v (α * N) ≤ 1 := by rw [map_mul]; exact mul_le_one' hα hN
  have h_j_bound_2 : ∀ X, v (α * N * X) ≤ v X := fun X => by
    rw [map_mul]; exact mul_le_of_le_one_left' alpha_le_n
  have f_t_bound : ∀ X, v (α * X * D N) ≤ v X * M := fun X => by
    rw [map_mul, map_mul]
    exact mul_le_mul' (mul_le_of_le_one_left' hα) hDN
  rcases k with _ | _ | k
  · simp
  · simp only [zero_add, pow_one]
    refine ⟨by rw [map_mul]; exact mul_le_mul_left (h1 rfl) _, ?_⟩
    rw [hD, map_sub D]
    refine (v.map_add _ _).trans (max_le_max ?_ (f_t_bound _))
    rw [map_mul]; exact mul_le_mul_left (h1 rfl) _
  · have h_last_bound : lam ^ (k + 2 - 1) ≤ lam := pow_le_of_le_one zero_le hl (by omega)
    have hW : v (x ^ (k + 2) - y ^ (k + 2)) ≤ v (x - y) * lam :=
      (valuation_pow_sub_pow_bound v hx hy _).trans (mul_le_mul_right h_last_bound _)
    refine ⟨(h_j_bound_2 _).trans (by rw [mul_comm]; exact hW), ?_⟩
    have h_bound_10 : D (x ^ (k + 2) - y ^ (k + 2)) =
        ((k + 2 : ℕ) : F) * (x ^ (k + 1) * (D x - D y) + (x ^ (k + 1) - y ^ (k + 1)) * D y) := by
      rw [map_sub D, D.leibniz_pow, D.leibniz_pow]
      simp only [nsmul_eq_mul, smul_eq_mul]
      rw [show k + 2 - 1 = k + 1 by omega]
      ring
    rw [hD]
    refine (v.map_add _ _).trans (max_le ?_ ?_)
    · refine (h_j_bound_2 _).trans ?_
      rw [h_bound_10, map_mul]
      refine (mul_le_of_le_one_left' (valuation_nat_cast_le_one_valuation_uniqueness_convergence v _)).trans ((v.map_add _ _).trans ?_)
      refine max_le_max ?_ ?_
      · rw [map_mul, map_pow]
        refine mul_le_mul_left ?_ _
        exact (pow_le_pow_left' hx _).trans (pow_le_of_le_one zero_le hl (by omega))
      · rw [map_mul]
        refine mul_le_mul' ?_ h_d_eq_eval
        refine (valuation_pow_sub_pow_bound v hx hy _).trans ?_
        exact mul_le_of_le_one_right' (pow_le_one₀ zero_le hl)
    · refine (f_t_bound _).trans (le_max_of_le_right ?_)
      exact mul_le_mul_left (hW.trans (mul_le_of_le_one_right' hl)) _

theorem derivation_pow_valuation_bound {K F : Type} [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)
    (D : Derivation K F F) {x : F} {M : Γ} (hx : v x ≤ 1) (hD : v (D x) ≤ M) (n : ℕ) :
    v (D (x ^ n)) ≤ M := by
  rw [D.leibniz_pow, nsmul_eq_mul, smul_eq_mul, map_mul, map_mul, map_pow]
  refine (mul_le_of_le_one_left' (valuation_nat_cast_le_one_valuation_uniqueness_convergence v n)).trans ?_
  exact (mul_le_of_le_one_left' (pow_le_one₀ zero_le hx)).trans hD

theorem derivation_mul_valuation_bound_valuation_uniqueness_convergence {K F : Type} [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)
    (D : Derivation K F F) {x y : F} {M : Γ} (hx : v x ≤ 1) (hy : v y ≤ 1) (rep_zero_witness : v (D x) ≤ M)
    (h_d_eq_eval : v (D y) ≤ M) : v (D (x * y)) ≤ M := by
  rw [D.leibniz, smul_eq_mul, smul_eq_mul]
  refine v.map_add_le ?_ ?_
  · rw [map_mul]; exact (mul_le_of_le_one_left' hx).trans h_d_eq_eval
  · rw [map_mul]; exact (mul_le_of_le_one_left' hy).trans rep_zero_witness

theorem multivar_poly_valuation_lipschitz_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (w : Valuation F Γ) (h0 : ∀ g, valuation_int_part (w g) = 0)
    (h1 : ∀ t : PadicAlgCl p, log_cubed_bound (w (algebraMap _ F t)) = Real.log ‖t‖)
    (D : Derivation (PadicAlgCl p) F F) {z c' : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hint : ∀ m, ‖Φ.coeff m‖ ≤ 1) {lam M : Γ} (hl : lam ≤ 1)
    (house_one_le_one_house_function_and_theta_polynomials : w (algebraMap _ F (Φ.coeff (Finsupp.single 2 1))) ≤ lam)
    (hz : w z ≤ lam) (hc : w c' ≤ lam) (hDz : w (D z) ≤ M) (hdc_2 : w (D c') ≤ M)
    {x y : F} (hx : w x ≤ lam) (hy : w y ≤ lam) (h_d_eq_eval : w (D y) ≤ M) :
    w (MvPolynomial.aeval ![z, c', x] Φ - MvPolynomial.aeval ![z, c', y] Φ) ≤ lam * w (x - y) ∧
    w (D (MvPolynomial.aeval ![z, c', x] Φ) - D (MvPolynomial.aeval ![z, c', y] Φ)) ≤
      max (lam * w (D x - D y)) (w (x - y) * M) := by
  have e : ∀ t : F, MvPolynomial.aeval ![z, c', t] Φ = ∑ m ∈ Φ.support,
      algebraMap _ F (Φ.coeff m) * (z ^ m 0 * c' ^ m 1) * t ^ m 2 := by
    intro t
    rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  have hsplit : ∀ m, algebraMap _ F (Φ.coeff m) * (z ^ m 0 * c' ^ m 1) * x ^ m 2 -
      algebraMap _ F (Φ.coeff m) * (z ^ m 0 * c' ^ m 1) * y ^ m 2 =
      algebraMap _ F (Φ.coeff m) * (z ^ m 0 * c' ^ m 1) * (x ^ m 2 - y ^ m 2) := fun m => by ring
  have hT : ∀ m, _ := fun m => derivation_pow_diff_valuation_bound w D (α := algebraMap _ F (Φ.coeff m))
      (N := z ^ m 0 * c' ^ m 1) (x := x) (y := y) (lam := lam) (M := M) (m 2) hl
      (by simpa using valuation_mono_of_norm_le h0 h1 (t := 1) (by simpa using hint m))
      (D.map_algebraMap _)
      (by rw [map_mul, map_pow, map_pow]
          exact mul_le_one' (pow_le_one₀ zero_le (hz.trans hl)) (pow_le_one₀ zero_le (hc.trans hl)))
      (derivation_mul_valuation_bound_valuation_uniqueness_convergence w D (by rw [map_pow]; exact pow_le_one₀ zero_le (hz.trans hl))
        (by rw [map_pow]; exact pow_le_one₀ zero_le (hc.trans hl))
        (derivation_pow_valuation_bound w D (hz.trans hl) hDz _) (derivation_pow_valuation_bound w D (hc.trans hl) hdc_2 _))
      hx hy h_d_eq_eval (fun hm => ?_)
  · rw [e, e]
    refine ⟨?_, ?_⟩
    · rw [← Finset.sum_sub_distrib]
      refine w.map_sum_le fun m _ => ?_
      rw [hsplit]; exact (hT m).1
    · rw [← map_sub D, ← Finset.sum_sub_distrib, map_sum D]
      refine w.map_sum_le fun m _ => ?_
      rw [hsplit]; exact (hT m).2
  · have hα : w (algebraMap _ F (Φ.coeff m)) ≤ 1 := by
      simpa using valuation_mono_of_norm_le h0 h1 (t := 1) (by simpa using hint m)
    by_cases h_val_bound_25 : m 0 = 0 ∧ m 1 = 0
    · have hm' : m = Finsupp.single 2 1 := by
        ext i
        fin_cases i <;> simp [h_val_bound_25.1, h_val_bound_25.2, hm]
      rw [h_val_bound_25.1, h_val_bound_25.2, pow_zero, pow_zero, mul_one, mul_one, hm']
      exact house_one_le_one_house_function_and_theta_polynomials
    · rw [map_mul, map_mul, map_pow, map_pow]
      refine mul_le_of_le_one_left' hα |>.trans ?_
      rcases not_and_or.mp h_val_bound_25 with h | h
      · exact mul_le_of_le_one_right' (pow_le_one₀ zero_le (hc.trans hl)) |>.trans
          ((pow_le_of_le_one zero_le (hz.trans hl) h).trans hz)
      · exact mul_le_of_le_one_left' (pow_le_one₀ zero_le (hz.trans hl)) |>.trans
          ((pow_le_of_le_one zero_le (hc.trans hl) h).trans hc)

theorem approximation_product_closed_under_mul {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (D : Derivation K F F) (L : IntermediateField K F) {h1 h2 : F}
    (a1 : ∀ γ : Γ, γ ≠ 0 → ∃ r ∈ L, w (h1 - r) < γ ∧ w (D h1 - D r) < γ)
    (a2 : ∀ γ : Γ, γ ≠ 0 → ∃ r ∈ L, w (h2 - r) < γ ∧ w (D h2 - D r) < γ) :
    ∀ γ : Γ, γ ≠ 0 → ∃ r ∈ L, w (h1 * h2 - r) < γ ∧ w (D (h1 * h2) - D r) < γ := by
  intro γ hγ
  set W := max (max (max (w h1) (w h2)) (max (w (D h1)) (w (D h2)))) 1 with hW
  have implies_sum_bounds : 1 ≤ W := le_max_right _ _
  have h_w_nonneg : W ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one implies_sum_bounds)
  set g' := min 1 (γ / W) with hg'
  have hg0 : g' ≠ 0 := by
    rw [hg']; rcases min_choice (1 : Γ) (γ / W) with h | h <;> rw [h]
    · exact one_ne_zero
    · exact div_ne_zero hγ h_w_nonneg
  have h_first_2 : W * g' ≤ γ := by
    calc W * g' ≤ W * (γ / W) := mul_le_mul_right (min_le_right _ _) _
      _ = γ := by rw [mul_div_cancel₀ _ h_w_nonneg]
  have H_product_rule : ∀ x y : F, w x ≤ W → w y < g' → w (x * y) < γ := fun x y hx hy => by
    rw [map_mul]
    exact lt_of_lt_of_le (lt_of_le_of_lt (mul_le_mul_left hx _)
      (mul_lt_mul_of_pos_left hy (zero_lt_iff.mpr h_w_nonneg))) h_first_2
  have h_dual_compatibility : ∀ x y : F, w x < g' → w y ≤ W → w (x * y) < γ := fun x y hx hy => by
    rw [mul_comm]; exact H_product_rule y x hy hx
  have hsub : ∀ x y : F, w x < γ → w y < γ → w (x - y) < γ := fun x y hx hy => by
    rw [sub_eq_add_neg]; exact w.map_add_lt hx (by rwa [w.map_neg])
  have hle : ∀ x : F, w x < g' → w x ≤ W := fun x hx =>
    (hx.le.trans (min_le_left _ _)).trans implies_sum_bounds
  obtain ⟨r1, hr1, e1, f1⟩ := a1 g' hg0
  obtain ⟨r2, norm_inv_two_real_le_one, e2, f2⟩ := a2 g' hg0
  have g23_has_valuation_one : w h1 ≤ W := le_max_of_le_left (le_max_of_le_left (le_max_left _ _))
  have product_le_exponential : w h2 ≤ W := le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
  have card_le_two_pow_threshold : w (D h1) ≤ W := le_max_of_le_left (le_max_of_le_right (le_max_left _ _))
  have complex_expression_le_bound : w (D h2) ≤ W := le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
  refine ⟨r1 * r2, L.mul_mem hr1 norm_inv_two_real_le_one, ?_, ?_⟩
  · have e : h1 * h2 - r1 * r2 = h1 * (h2 - r2) + (h1 - r1) * h2 - (h1 - r1) * (h2 - r2) := by ring
    rw [e]
    exact hsub _ _ (w.map_add_lt (H_product_rule _ _ g23_has_valuation_one e2) (h_dual_compatibility _ _ e1 product_le_exponential)) (h_dual_compatibility _ _ e1 (hle _ e2))
  · have e : D (h1 * h2) - D (r1 * r2) = D h1 * (h2 - r2) + h1 * (D h2 - D r2) +
        (D h1 - D r1) * h2 + (h1 - r1) * D h2 - (D h1 - D r1) * (h2 - r2) -
        (h1 - r1) * (D h2 - D r2) := by
      rw [D.leibniz, D.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
    rw [e]
    refine hsub _ _ (hsub _ _ (w.map_add_lt (w.map_add_lt (w.map_add_lt (H_product_rule _ _ card_le_two_pow_threshold e2)
      (H_product_rule _ _ g23_has_valuation_one f2)) (h_dual_compatibility _ _ f1 product_le_exponential)) (h_dual_compatibility _ _ e1 complex_expression_le_bound)) (h_dual_compatibility _ _ f1 (hle _ e2)))
      (h_dual_compatibility _ _ e1 (hle _ f2))

theorem approximation_derivation_mul_bound {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (D : Derivation K F F) (L : IntermediateField K F) (s : F) (d : Γ)
    (hL : ∀ r ∈ L, w (D r * s) ≤ w r * d) {h : F}
    (recursive_sequence_def : ∀ γ : Γ, γ ≠ 0 → ∃ r ∈ L, w (h - r) < γ ∧ w (D h - D r) < γ) :
    w (D h * s) ≤ w h * d := by
  by_cases hD : D h = 0
  · simp [hD]
  by_cases hh : h = 0
  · simp [hh]
  have linear_map_diff : w h ≠ 0 := (Valuation.ne_zero_iff w).mpr hh
  have h_witness_27 : w (D h) ≠ 0 := (Valuation.ne_zero_iff w).mpr hD
  obtain ⟨r, hr, e, f⟩ := recursive_sequence_def (min (w h) (w (D h))) (by
    rcases min_choice (w h) (w (D h)) with h' | h' <;> rw [h'] <;> assumption)
  have scaled_lambda : w r = w h :=
    w.map_eq_of_sub_lt (by rw [w.map_sub_swap]; exact e.trans_le (min_le_left _ _))
  have fr : w (D r) = w (D h) :=
    w.map_eq_of_sub_lt (by rw [w.map_sub_swap]; exact f.trans_le (min_le_right _ _))
  rw [map_mul, ← fr, ← map_mul, ← scaled_lambda]
  exact hL r hr

theorem derivation_rho_valuation_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : minimal_polynomial_condition_valuation_derivation_framework z c η Φ) {a ρ : PadicAlgCl p} (ha : good_sequence_properties c a ρ) {w : Valuation F Γ}
    (hw : valuation_conditions_valuation_uniqueness_convergence z η a ρ w) (D : Derivation (PadicAlgCl p) F F) :
    ∀ g, w (D g * algebraMap _ F ρ) ≤ w g * w (D z) := by
  intro g
  have hρ : ρ ≠ 0 := ha.2.1
  obtain ⟨coordinate_satisfies_H, hc1, norm_nonneg_z⟩ := valuation_conditions_from ha hw
  have h0 := hw.1
  have h1 := hw.2.1
  have hη := hw.2.2.2
  set c' := algebraMap (PadicAlgCl p) F c / z with hc'
  set L := IntermediateField.adjoin (PadicAlgCl p) ({z} : Set F) with hL
  have z_not_in_lattice : z ∈ L := IntermediateField.mem_adjoin_simple_self _ _
  have c_prime_formula : c' ∈ L := L.div_mem (L.algebraMap_mem c) z_not_in_lattice
  set lam := max (max (w z) (w c'))
    (max (w η) (w (algebraMap _ F (Φ.coeff (Finsupp.single 2 1))))) with is_homogeneous
  have house_one_le_one_house_function_and_theta_polynomials : w (algebraMap _ F (Φ.coeff (Finsupp.single 2 1))) < 1 := by
    simpa using valuation_strict_mono_of_norm_lt h1 (t := 1) (by simpa using hE.one)
  have l_ne_one : lam < 1 := max_lt (max_lt coordinate_satisfies_H hc1) (max_lt hη house_one_le_one_house_function_and_theta_polynomials)
  have h_eval_vanishes : w z ≤ lam := le_max_of_le_left (le_max_left _ _)
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : w c' ≤ lam := le_max_of_le_left (le_max_right _ _)
  have h_eta_in_index : w η ≤ lam := le_max_of_le_right (le_max_left _ _)
  have gaussians_is_gaussian : w (algebraMap _ F (Φ.coeff (Finsupp.single 2 1))) ≤ lam :=
    le_max_of_le_right (le_max_right _ _)
  have h_last_bound : lam ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr norm_nonneg_z) h_eval_vanishes)
  have h_val_int_zero_4 : valuation_int_part lam = 0 := by
    rcases max_choice (max (w z) (w c'))
        (max (w η) (w (algebraMap _ F (Φ.coeff (Finsupp.single 2 1))))) with h | h <;>
      rw [is_homogeneous, h]
    · rcases max_choice (w z) (w c') with h' | h' <;> rw [h'] <;> exact h0 _
    · rcases max_choice (w η) (w (algebraMap _ F (Φ.coeff (Finsupp.single 2 1)))) with h' | h' <;>
        rw [h'] <;> exact h0 _
  have hlg : log_cubed_bound lam < 0 := valuation_neg_log_of_lt_one h_last_bound h_val_int_zero_4 l_ne_one
  set M := max (max (w (D z)) (w (D c'))) (w (D η)) with hM
  set Ψ : F → F := fun x => MvPolynomial.aeval ![z, c', x] Φ with hΨ
  have bounded_integral_power_and_root : Ψ η = η := hE.root.symm
  have h_psi_maps_to_l : ∀ x ∈ L, Ψ x ∈ L := by
    intro x hx
    have key : ∀ P : MvPolynomial (Fin 3) (PadicAlgCl p), MvPolynomial.aeval ![z, c', x] P ∈ L :=
      fun P => MvPolynomial.induction_on (motive := fun P => MvPolynomial.aeval ![z, c', x] P ∈ L) P
        (fun a => by rw [MvPolynomial.aeval_C]; exact L.algebraMap_mem a)
        (fun P Q hP hQ => by rw [map_add]; exact L.add_mem hP hQ)
        (fun P i hP => by
          rw [map_mul, MvPolynomial.aeval_X]
          refine L.mul_mem hP ?_
          fin_cases i
          · exact z_not_in_lattice
          · exact c_prime_formula
          · exact hx)
    exact key Φ
  have is_match_at : ∀ N : ℕ, Ψ^[N] 0 ∈ L ∧ w (Ψ^[N] 0) ≤ lam ∧ w (Ψ^[N] 0 - η) ≤ lam ^ (N + 1) ∧
      w (D (Ψ^[N] 0) - D η) ≤ lam ^ N * M := by
    intro N
    induction N with
    | zero =>
      simp only [Function.iterate_zero, id, zero_add, pow_one, pow_zero, one_mul, zero_sub,
        map_zero, Valuation.map_neg]
      exact ⟨L.zero_mem, zero_le, h_eta_in_index, le_max_right _ _⟩
    | succ N ih =>
      obtain ⟨hxL, hx, he, hf⟩ := ih
      have hC := multivar_poly_valuation_lipschitz_bound w h0 h1 D hE.int l_ne_one.le gaussians_is_gaussian h_eval_vanishes nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
        (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_left (le_max_right _ _)) hx h_eta_in_index
        (le_max_right _ _)
      rw [Function.iterate_succ_apply']
      have e1 : w (Ψ (Ψ^[N] 0) - η) ≤ lam ^ (N + 1 + 1) := by
        calc w (Ψ (Ψ^[N] 0) - η) = w (Ψ (Ψ^[N] 0) - Ψ η) := by rw [bounded_integral_power_and_root]
          _ ≤ lam * w (Ψ^[N] 0 - η) := hC.1
          _ ≤ lam * lam ^ (N + 1) := mul_le_mul_right he _
          _ = lam ^ (N + 1 + 1) := by rw [pow_succ' lam (N + 1)]
      refine ⟨h_psi_maps_to_l _ hxL, ?_, e1, ?_⟩
      · have e2 : Ψ (Ψ^[N] 0) = η + (Ψ (Ψ^[N] 0) - η) := by ring
        rw [e2]
        exact w.map_add_le h_eta_in_index (e1.trans (pow_le_of_le_one zero_le l_ne_one.le (by omega)))
      · calc w (D (Ψ (Ψ^[N] 0)) - D η) = w (D (Ψ (Ψ^[N] 0)) - D (Ψ η)) := by rw [bounded_integral_power_and_root]
          _ ≤ max (lam * w (D (Ψ^[N] 0) - D η)) (w (Ψ^[N] 0 - η) * M) := hC.2
          _ ≤ lam ^ (N + 1) * M := by
            refine max_le ?_ (mul_le_mul_left he _)
            calc lam * w (D (Ψ^[N] 0) - D η) ≤ lam * (lam ^ N * M) := mul_le_mul_right hf _
              _ = lam ^ (N + 1) * M := by rw [pow_succ', mul_assoc]
  have eta_sq_eq_sum : ∀ γ : Γ, γ ≠ 0 → ∃ r ∈ L, w (η - r) < γ ∧ w (D η - D r) < γ := by
    intro γ hγ
    obtain ⟨N, hN⟩ := exists_pow_mul_lt_of_neg_log h_last_bound hlg (max M 1) hγ
    obtain ⟨hxL, -, he, hf⟩ := is_match_at N
    have hb : lam ^ N ≤ lam ^ N * max M 1 := le_mul_of_one_le_right' (le_max_right _ _)
    refine ⟨_, hxL, ?_, ?_⟩
    · rw [w.map_sub_swap]
      exact lt_of_le_of_lt
        (he.trans ((pow_le_pow_right_of_le_one' l_ne_one.le (Nat.le_succ N)).trans hb)) hN
    · rw [w.map_sub_swap]
      exact lt_of_le_of_lt (hf.trans (mul_le_mul_right (le_max_left _ _) _)) hN
  let S : Subalgebra (PadicAlgCl p) F :=
    { carrier := {h | ∀ γ : Γ, γ ≠ 0 → ∃ r ∈ L, w (h - r) < γ ∧ w (D h - D r) < γ}
      mul_mem' := fun {a b} ha hb => approximation_product_closed_under_mul w D L ha hb
      one_mem' := fun γ hγ => ⟨1, L.one_mem, by simpa using zero_lt_iff.mpr hγ,
        by simpa using zero_lt_iff.mpr hγ⟩
      add_mem' := fun {a b} ha hb γ hγ => by
        obtain ⟨r1, hr1, e1, f1⟩ := ha γ hγ
        obtain ⟨r2, norm_inv_two_real_le_one, e2, f2⟩ := hb γ hγ
        refine ⟨r1 + r2, L.add_mem hr1 norm_inv_two_real_le_one, ?_, ?_⟩
        · rw [show a + b - (r1 + r2) = (a - r1) + (b - r2) by ring]
          exact w.map_add_lt e1 e2
        · rw [map_add D, map_add D,
            show D a + D b - (D r1 + D r2) = (D a - D r1) + (D b - D r2) by ring]
          exact w.map_add_lt f1 f2
      zero_mem' := fun γ hγ => ⟨0, L.zero_mem, by simpa using zero_lt_iff.mpr hγ,
        by simpa using zero_lt_iff.mpr hγ⟩
      algebraMap_mem' := fun t γ hγ => ⟨algebraMap _ F t, L.algebraMap_mem t,
        by simpa using zero_lt_iff.mpr hγ, by simpa using zero_lt_iff.mpr hγ⟩ }
  have cubic_diophantine_bound_for_helper_fn : ∀ h ∈ Algebra.adjoin (PadicAlgCl p) ({z, η} : Set F),
      w (D h * algebraMap _ F ρ) ≤ w h * w (D z) := by
    intro h hh
    have hS : h ∈ S := Algebra.adjoin_le (S := S) (by
      rintro x (rfl | rfl)
      · exact fun γ hγ => ⟨x, z_not_in_lattice, by simpa using zero_lt_iff.mpr hγ,
          by simpa using zero_lt_iff.mpr hγ⟩
      · exact eta_sq_eq_sum) hh
    exact approximation_derivation_mul_bound w D L _ _ (derivation_adjoin_bound hρ hw D) hS
  have hg : g ∈ IntermediateField.adjoin (PadicAlgCl p) ({z, η} : Set F) := by
    rw [hE.gen]; exact IntermediateField.mem_top
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hg
  exact derivation_div_bound D _ _ (cubic_diophantine_bound_for_helper_fn r hr) (cubic_diophantine_bound_for_helper_fn s hs)

def poly_X_minus_aeval {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [Algebra (PadicAlgCl p) R]
    (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) (x y : R) : R[X] :=
  X - MvPolynomial.aeval ![C x, C y, X] Φ


theorem norm_sum_lt_one_valuation_uniqueness_convergence {p : ℕ} [Fact p.Prime] {ι : Type} (s : Finset ι)
    (f : ι → PadicAlgCl p) (h : ∀ i ∈ s, ‖f i‖ < 1) : ‖∑ i ∈ s, f i‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · exact h j (Finset.mem_insert_self _ _)
    · exact ih fun i hi => h i (Finset.mem_insert_of_mem hi)

theorem norm_multiset_sum_le_one {p : ℕ} [Fact p.Prime] (s : Multiset (PadicAlgCl p))
    (h : ∀ x ∈ s, ‖x‖ ≤ 1) : ‖s.sum‖ ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact h a (Multiset.mem_cons_self _ _)
    · exact ih fun x hx => h x (Multiset.mem_cons_of_mem hx)

theorem poly_X_minus_aeval_map_compat {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R]
    [Algebra (PadicAlgCl p) R] [CommRing S] [Algebra (PadicAlgCl p) S]
    (f : R →ₐ[PadicAlgCl p] S) (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) (x y : R) :
    (poly_X_minus_aeval Φ x y).map (f : R →+* S) = poly_X_minus_aeval Φ (f x) (f y) := by
  have h := MvPolynomial.comp_aeval_apply (f := ![C x, C y, X]) (Polynomial.mapAlgHom f) Φ
  simp only [poly_X_minus_aeval, Polynomial.map_sub, Polynomial.map_X]
  congr 1
  rw [← Polynomial.coe_mapAlgHom, h]
  refine congrArg (fun g => MvPolynomial.aeval g Φ) ?_
  funext i
  fin_cases i <;> simp

theorem product_four_reals_lt_one {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (imaginary_part_inequality : a ≤ 1) (hb1 : b ≤ 1) (hc1 : c ≤ 1) (moller_column_decomposition : d ≤ 1)
    (h : a < 1 ∨ b < 1 ∨ c < 1 ∨ d < 1) : a * b * c * d < 1 := by
  have hab : a * b ≤ 1 := by nlinarith
  have habc : a * b * c ≤ 1 := by nlinarith [mul_nonneg ha hb]
  rcases h with h | h | h | h
  · calc a * b * c * d ≤ a * 1 * 1 * 1 := by gcongr
      _ < 1 := by simpa using h
  · calc a * b * c * d ≤ 1 * b * 1 * 1 := by gcongr
      _ < 1 := by simpa using h
  · calc a * b * c * d ≤ 1 * 1 * c * 1 := by gcongr
      _ < 1 := by simpa using h
  · calc a * b * c * d ≤ 1 * d := by gcongr
      _ < 1 := by simpa using h

theorem product_five_reals_lt_one {a b c d e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : 0 ≤ e) (imaginary_part_inequality : a ≤ 1) (hb1 : b ≤ 1) (hc1 : c ≤ 1) (moller_column_decomposition : d ≤ 1) (he1 : e ≤ 1)
    (h : a < 1 ∨ b < 1 ∨ c < 1 ∨ d < 1 ∨ e < 1) : a * b * c * d * e < 1 := by
  rcases h with h | h | h | h | h
  · exact (mul_le_of_le_one_right (by positivity) he1).trans_lt
      (product_four_reals_lt_one ha hb hc hd imaginary_part_inequality hb1 hc1 moller_column_decomposition (Or.inl h))
  · exact (mul_le_of_le_one_right (by positivity) he1).trans_lt
      (product_four_reals_lt_one ha hb hc hd imaginary_part_inequality hb1 hc1 moller_column_decomposition (Or.inr (Or.inl h)))
  · exact (mul_le_of_le_one_right (by positivity) he1).trans_lt
      (product_four_reals_lt_one ha hb hc hd imaginary_part_inequality hb1 hc1 moller_column_decomposition (Or.inr (Or.inr (Or.inl h))))
  · exact (mul_le_of_le_one_right (by positivity) he1).trans_lt
      (product_four_reals_lt_one ha hb hc hd imaginary_part_inequality hb1 hc1 moller_column_decomposition (Or.inr (Or.inr (Or.inr h))))
  · have h4 : a * b * c * d ≤ 1 := by nlinarith [mul_nonneg ha hb, mul_nonneg (mul_nonneg ha hb) hc]
    calc a * b * c * d * e ≤ 1 * e := by gcongr
      _ < 1 := by simpa using h

theorem aeval_monomial_expansion_valuation_uniqueness_convergence {p : ℕ} [Fact p.Prime] (x y : PadicAlgCl p)
    (m : Fin 3 →₀ ℕ) (c : PadicAlgCl p) :
    MvPolynomial.aeval ![C x, C y, (X : (PadicAlgCl p)[X])] (MvPolynomial.monomial m c) =
      C (c * x ^ m 0 * y ^ m 1) * X ^ m 2 := by
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
    Fin.prod_univ_three]
  simp [C_mul, C_pow, mul_assoc]

theorem aeval_poly_eval_and_derivative_norm_lt_one {p : ℕ} [Fact p.Prime] {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hint : ∀ m, ‖Φ.coeff m‖ ≤ 1) (h0 : ‖Φ.coeff 0‖ < 1) (h1 : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1)
    {x y t : PadicAlgCl p} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (ht : ‖t‖ < 1) :
    ‖(MvPolynomial.aeval ![C x, C y, (X : (PadicAlgCl p)[X])] Φ).eval t‖ < 1 ∧
      ‖(MvPolynomial.aeval ![C x, C y, (X : (PadicAlgCl p)[X])] Φ).derivative.eval t‖ < 1 := by
  have hΦ := Φ.support_sum_monomial_coeff
  rw [← hΦ, map_sum]
  simp only [aeval_monomial_expansion_valuation_uniqueness_convergence, eval_finsetSum, derivative_sum, derivative_C_mul_X_pow,
    eval_mul, eval_C, eval_pow, eval_X]
  have hxn : ∀ n : ℕ, ‖x ^ n‖ ≤ 1 := fun n => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx.le
  have h_y_pow_ne_zero : ∀ n : ℕ, ‖y ^ n‖ ≤ 1 := fun n => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hy.le
  have alternative_bound_from_bundle_holds : ∀ n : ℕ, ‖t ^ n‖ ≤ 1 := fun n => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ht.le
  have hxs : ∀ n : ℕ, n ≠ 0 → ‖x ^ n‖ < 1 := fun n hn => by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hx hn
  have unique_derivation_implies_homogeneous_irreducibility : ∀ n : ℕ, n ≠ 0 → ‖y ^ n‖ < 1 := fun n hn => by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hy hn
  have height_one_spectrum_of_maximal : ∀ n : ℕ, n ≠ 0 → ‖t ^ n‖ < 1 := fun n hn => by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) ht hn
  have hN : ∀ n : ℕ, ‖((n : ℕ) : PadicAlgCl p)‖ ≤ 1 := fun n =>
    IsUltrametricDist.norm_natCast_le_one _ n
  have hm0 : ∀ m : Fin 3 →₀ ℕ, m 0 = 0 → m 1 = 0 → m 2 = 0 → m = 0 := fun m a b c => by
    ext i; fin_cases i <;> simp [a, b, c]
  have hm1 : ∀ m : Fin 3 →₀ ℕ, m 0 = 0 → m 1 = 0 → m 2 = 1 → m = Finsupp.single 2 1 :=
    fun m a b c => by ext i; fin_cases i <;> simp [a, b, c]
  constructor
  · refine norm_sum_lt_one_valuation_uniqueness_convergence _ _ fun m _ => ?_
    rw [norm_mul, norm_mul, norm_mul]
    refine product_four_reals_lt_one (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (hint m) (hxn _) (h_y_pow_ne_zero _) (alternative_bound_from_bundle_holds _) ?_
    by_cases a0 : m 0 = 0
    · by_cases index_three : m 1 = 0
      · by_cases c0 : m 2 = 0
        · left; rw [hm0 m a0 index_three c0]; exact h0
        · exact Or.inr (Or.inr (Or.inr (height_one_spectrum_of_maximal _ c0)))
      · exact Or.inr (Or.inr (Or.inl (unique_derivation_implies_homogeneous_irreducibility _ index_three)))
    · exact Or.inr (Or.inl (hxs _ a0))
  · refine norm_sum_lt_one_valuation_uniqueness_convergence _ _ fun m _ => ?_
    rw [norm_mul, norm_mul, norm_mul, norm_mul]
    refine product_five_reals_lt_one (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (norm_nonneg _) (hint m) (hxn _) (h_y_pow_ne_zero _) (hN _) (alternative_bound_from_bundle_holds _) ?_
    by_cases a0 : m 0 = 0
    · by_cases index_three : m 1 = 0
      · by_cases c0 : m 2 = 0
        · right; right; right; left; simp [c0]
        · by_cases c1 : m 2 = 1
          · left; rw [hm1 m a0 index_three c1]; exact h1
          · exact Or.inr (Or.inr (Or.inr (Or.inr (height_one_spectrum_of_maximal _ (by omega)))))
      · exact Or.inr (Or.inr (Or.inl (unique_derivation_implies_homogeneous_irreducibility _ index_three)))
    · exact Or.inr (Or.inl (hxs _ a0))

theorem exists_simple_root_of_poly_X_minus_aeval {p : ℕ} [Fact p.Prime] {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hint : ∀ m, ‖Φ.coeff m‖ ≤ 1) (h0 : ‖Φ.coeff 0‖ < 1) (h1 : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1)
    {x y : PadicAlgCl p} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    ∃ t : PadicAlgCl p, ‖t‖ < 1 ∧ (poly_X_minus_aeval Φ x y).eval t = 0 ∧
      (poly_X_minus_aeval Φ x y).derivative.eval t ≠ 0 := by
  set Ψ := MvPolynomial.aeval ![C x, C y, (X : (PadicAlgCl p)[X])] Φ with hΨ
  have hg : poly_X_minus_aeval Φ x y = X - Ψ := rfl
  have homogeneous_poly_deriv_at_zero : ∀ t : PadicAlgCl p, ‖t‖ < 1 → (poly_X_minus_aeval Φ x y).derivative.eval t ≠ 0 := by
    intro t ht h
    rw [hg, derivative_sub, derivative_X, eval_sub, eval_one, sub_eq_zero] at h
    have := (aeval_poly_eval_and_derivative_norm_lt_one hint h0 h1 hx hy ht).2
    rw [← h, norm_one] at this
    exact lt_irrefl _ this
  suffices ∃ t : PadicAlgCl p, ‖t‖ < 1 ∧ (poly_X_minus_aeval Φ x y).eval t = 0 from
    let ⟨t, ht, h⟩ := this; ⟨t, ht, h, homogeneous_poly_deriv_at_zero t ht⟩
  have hz := aeval_poly_eval_and_derivative_norm_lt_one hint h0 h1 hx hy (t := 0) (by simp)
  by_cases hg0 : (poly_X_minus_aeval Φ x y).eval 0 = 0
  · exact ⟨0, by simp, hg0⟩
  by_contra hno
  push Not at hno
  have hs := (IsAlgClosed.splits (poly_X_minus_aeval Φ x y)).eval_derivative_eq_eval_mul_sum hg0
  have hsum : ‖((poly_X_minus_aeval Φ x y).roots.map fun r => 1 / (0 - r)).sum‖ ≤ 1 := by
    refine norm_multiset_sum_le_one _ fun w hw => ?_
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hw
    have hr1 : 1 ≤ ‖r‖ := by
      by_contra hlt
      push Not at hlt
      exact hno r hlt (Polynomial.mem_roots'.mp hr).2
    rw [norm_div, norm_one, zero_sub, norm_neg]
    exact div_le_one_of_le₀ hr1 (norm_nonneg _)
  have complex_sign_to_zmod2 : ‖(poly_X_minus_aeval Φ x y).eval 0‖ < 1 := by
    rw [hg, eval_sub, eval_X, zero_sub, norm_neg]; exact hz.1
  have hd : ‖(poly_X_minus_aeval Φ x y).derivative.eval 0‖ < 1 := by
    rw [hs, norm_mul]
    calc _ ≤ ‖(poly_X_minus_aeval Φ x y).eval 0‖ * 1 := by gcongr
      _ < 1 := by simpa using complex_sign_to_zmod2
  have h_coeff_eq_9 : (1 : PadicAlgCl p) = (poly_X_minus_aeval Φ x y).derivative.eval 0 +
      Ψ.derivative.eval 0 := by
    rw [hg, derivative_sub, derivative_X, eval_sub, eval_one]; ring
  have := IsUltrametricDist.norm_add_le_max ((poly_X_minus_aeval Φ x y).derivative.eval 0)
    (Ψ.derivative.eval 0)
  rw [← h_coeff_eq_9, norm_one] at this
  exact absurd this (not_le.mpr (max_lt hd hz.2))



def hensel_lemma_iterate {K : Type} [Field K] (G : (PowerSeries K)[X]) (x e : PowerSeries K) :
    ℕ → PowerSeries K
  | 0 => 0
  | n + 1 => hensel_lemma_iterate G x e n - e * G.eval (x + hensel_lemma_iterate G x e n)

theorem hensel_lemma_step_divisibility {K : Type} [Field K] (G : (PowerSeries K)[X]) (x e y : PowerSeries K)
    (he : e * G.derivative.eval x = 1) (hy : PowerSeries.X ∣ y) (n : ℕ)
    (hq : PowerSeries.X ^ (n + 1) ∣ G.eval (x + y)) :
    PowerSeries.X ^ (n + 2) ∣ G.eval (x + (y - e * G.eval (x + y))) := by
  obtain ⟨k, hk⟩ := binomExpansion G (x + y) (-(e * G.eval (x + y)))
  have h1 : x + (y - e * G.eval (x + y)) = x + y + -(e * G.eval (x + y)) := by ring
  rw [h1, hk]
  have h2 : G.eval (x + y) + G.derivative.eval (x + y) * -(e * G.eval (x + y)) +
      k * (-(e * G.eval (x + y))) ^ 2 =
      e * (G.eval (x + y) * (G.derivative.eval x - G.derivative.eval (x + y))) +
      k * (-(e * G.eval (x + y))) ^ 2 := by
    linear_combination (-(G.eval (x + y))) * he
  rw [h2]
  have hd : PowerSeries.X ∣ G.derivative.eval x - G.derivative.eval (x + y) := by
    refine dvd_trans ?_ (sub_dvd_eval_sub x (x + y) G.derivative)
    have : x - (x + y) = -y := by ring
    rw [this]
    exact (dvd_neg).mpr hy
  refine dvd_add (dvd_mul_of_dvd_right ?_ _) (dvd_mul_of_dvd_right ?_ _)
  · rw [pow_succ]
    exact mul_dvd_mul hq hd
  · have h3 : PowerSeries.X ^ (n + 1) ∣ -(e * G.eval (x + y)) :=
      (dvd_neg).mpr (dvd_mul_of_dvd_right hq _)
    have h4 := pow_dvd_pow_of_dvd h3 2
    rw [← pow_mul] at h4
    exact dvd_trans (pow_dvd_pow _ (by omega)) h4

theorem hensel_lemma_convergence {K : Type} [Field K] (G : (PowerSeries K)[X]) (x e : PowerSeries K)
    (he : e * G.derivative.eval x = 1) (h0 : PowerSeries.X ∣ G.eval x) (n : ℕ) :
    PowerSeries.X ∣ hensel_lemma_iterate G x e n ∧
      PowerSeries.X ^ (n + 1) ∣ G.eval (x + hensel_lemma_iterate G x e n) := by
  induction n with
  | zero => simpa [hensel_lemma_iterate] using h0
  | succ n ih =>
    refine ⟨?_, ?_⟩
    · simp only [hensel_lemma_iterate]
      refine dvd_sub ih.1 (dvd_mul_of_dvd_right (dvd_trans (dvd_pow_self _ (by omega)) ih.2) _)
    · simp only [hensel_lemma_iterate]
      exact hensel_lemma_step_divisibility G x e _ he ih.1 n ih.2

theorem power_series_partial_sum_divisibility {K : Type} [Field K] (G : (PowerSeries K)[X])
    (x e : PowerSeries K) (he : e * G.derivative.eval x = 1) (h0 : PowerSeries.X ∣ G.eval x)
    (i j : ℕ) (hij : i ≤ j) :
    PowerSeries.X ^ (i + 1) ∣ hensel_lemma_iterate G x e j - hensel_lemma_iterate G x e i := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have h1 : hensel_lemma_iterate G x e (j + 1) - hensel_lemma_iterate G x e i =
        -(e * G.eval (x + hensel_lemma_iterate G x e j)) +
        (hensel_lemma_iterate G x e j - hensel_lemma_iterate G x e i) := by
      simp only [hensel_lemma_iterate]; ring
    rw [h1]
    refine dvd_add ((dvd_neg).mpr (dvd_mul_of_dvd_right ?_ _)) ih
    exact dvd_trans (pow_dvd_pow _ (by omega)) (hensel_lemma_convergence G x e he h0 j).2

theorem power_series_infinite_divisibility_implies_zero {K : Type} [Field K] (φ : PowerSeries K)
    (h : ∀ n, PowerSeries.X ^ n ∣ φ) : φ = 0 := by
  ext m
  have := PowerSeries.X_pow_dvd_iff.mp (h (m + 1)) m (by omega)
  simpa using this

theorem hensel_lemma_simple_root_lift {K : Type} [Field K] {G : (PowerSeries K)[X]} {t : K}
    (h0 : (G.map PowerSeries.constantCoeff).eval t = 0)
    (h1 : (G.map PowerSeries.constantCoeff).derivative.eval t ≠ 0) :
    ∃ s : PowerSeries K, PowerSeries.constantCoeff s = t ∧ G.eval s = 0 := by
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ (H : (PowerSeries K)[X]) (y : PowerSeries K),
      PowerSeries.constantCoeff (H.eval y) = (H.map PowerSeries.constantCoeff).eval
        (PowerSeries.constantCoeff y) := by
    intro H y
    rw [eval_map, eval₂_at_apply]
  set x : PowerSeries K := PowerSeries.C t with hx
  have hxc : PowerSeries.constantCoeff x = t := by simp [hx]
  set d := G.derivative.eval x with hd
  have hdc : PowerSeries.constantCoeff d ≠ 0 := by
    rw [hd, homogeneous_form_eval_diophantine_approximation_main_2, hxc, ← derivative_map]
    exact h1
  have he : d⁻¹ * G.derivative.eval x = 1 := PowerSeries.inv_mul_cancel d hdc
  have h_min_spec : PowerSeries.X ∣ G.eval x := by
    rw [PowerSeries.X_dvd_iff, homogeneous_form_eval_diophantine_approximation_main_2, hxc]
    exact h0
  set Y := hensel_lemma_iterate G x d⁻¹ with hY
  let s' : PowerSeries K := PowerSeries.mk fun m => PowerSeries.coeff m (Y (m + 1))
  have hs' : ∀ n, PowerSeries.X ^ n ∣ s' - Y n := by
    intro n
    rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    have hc := power_series_partial_sum_divisibility G x d⁻¹ he h_min_spec (m + 1) n (by omega)
    rw [PowerSeries.X_pow_dvd_iff] at hc
    have := hc m (by omega)
    simp only [map_sub, s', PowerSeries.coeff_mk] at this ⊢
    rw [← hY] at this
    linear_combination -this
  have place_pos : PowerSeries.constantCoeff s' = 0 := by
    have h := (hensel_lemma_convergence G x d⁻¹ he h_min_spec 1).1
    rw [PowerSeries.X_dvd_iff] at h
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact h
  refine ⟨x + s', by rw [map_add, hxc, place_pos, add_zero], ?_⟩
  apply power_series_infinite_divisibility_implies_zero
  intro n
  have h2 : G.eval (x + s') = (G.eval (x + s') - G.eval (x + Y n)) + G.eval (x + Y n) := by ring
  rw [h2]
  refine dvd_add (dvd_trans ?_ (sub_dvd_eval_sub _ _ G)) ?_
  · have : x + s' - (x + Y n) = s' - Y n := by ring
    rw [this]
    exact hs' n
  · exact dvd_trans (pow_dvd_pow _ (by omega)) (hensel_lemma_convergence G x d⁻¹ he h_min_spec n).2


theorem aeval_eval_commute_valuation_uniqueness_convergence {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    [Algebra (PadicAlgCl p) R] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) (x y w : R) :
    (MvPolynomial.aeval ![C x, C y, X] Φ).eval w = MvPolynomial.aeval ![x, y, w] Φ := by
  induction Φ using MvPolynomial.induction_on with
  | C k => simp [Polynomial.algebraMap_apply]
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP =>
    simp only [map_mul, Polynomial.eval_mul, hP, MvPolynomial.aeval_X]
    congr 1
    fin_cases i <;> simp

theorem transcendental_embedding_existence {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : minimal_polynomial_condition_valuation_derivation_framework z c η Φ) {L : Type} [Field L] [Algebra (PadicAlgCl p) L] {x s : L}
    (hx : Transcendental (PadicAlgCl p) x)
    (kernel_nonzero_3 : poly_X_minus_aeval Φ x (algebraMap (PadicAlgCl p) L c / x) ≠ 0)
    (hs : (poly_X_minus_aeval Φ x (algebraMap (PadicAlgCl p) L c / x)).eval s = 0) :
    ∃ σ : F →ₐ[PadicAlgCl p] L, σ z = x ∧ σ η = s := by
  let E := (PadicAlgCl p)⟮z⟯
  let ψ : E →ₐ[PadicAlgCl p] L := (((PadicAlgCl p)⟮x⟯.val.comp
    (RatFunc.algEquivOfTranscendental x hx).toAlgHom).comp
    (RatFunc.algEquivOfTranscendental z hE.free).symm.toAlgHom)
  let h_z_mem_e : E := AdjoinSimple.gen _ z
  have hψ : ψ h_z_mem_e = x := by
    show ((RatFunc.algEquivOfTranscendental x hx)
      ((RatFunc.algEquivOfTranscendental z hE.free).symm (AdjoinSimple.gen _ z)) : L) = x
    rw [RatFunc.algEquivOfTranscendental_symm_gen, RatFunc.algEquivOfTranscendental_X]
  let lift_to_zmod_p_pow : E[X] := poly_X_minus_aeval Φ h_z_mem_e (algebraMap _ E c / h_z_mem_e)
  have hF : lift_to_zmod_p_pow.map (algebraMap E F) = poly_X_minus_aeval Φ z (algebraMap _ F c / z) := by
    have h := poly_X_minus_aeval_map_compat E.val Φ h_z_mem_e (algebraMap _ E c / h_z_mem_e)
    refine h.trans ?_
    simp [h_z_mem_e, map_div₀]
  have hL : lift_to_zmod_p_pow.map (ψ : E →+* L) = poly_X_minus_aeval Φ x (algebraMap _ L c / x) := by
    rw [poly_X_minus_aeval_map_compat]
    simp [map_div₀, hψ]
  have h_height_nonneg : lift_to_zmod_p_pow ≠ 0 := by
    intro h; apply kernel_nonzero_3; rw [← hL, h, Polynomial.map_zero]
  have bounded_integral_power_and_root : aeval η lift_to_zmod_p_pow = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hF, poly_X_minus_aeval, eval_sub, eval_X,
      aeval_eval_commute_valuation_uniqueness_convergence, ← hE.root, sub_self]
  have hint : IsIntegral E η := (isAlgebraic_iff_isIntegral).mp ⟨lift_to_zmod_p_pow, h_height_nonneg, bounded_integral_power_and_root⟩
  have htop : E⟮η⟯ = ⊤ := by
    rw [← IntermediateField.restrictScalars_eq_top_iff (K := PadicAlgCl p),
      IntermediateField.adjoin_adjoin_left, Set.singleton_union]
    exact hE.gen
  have total_coeff_degree : (minpoly E η).natDegree = lift_to_zmod_p_pow.natDegree := by
    rw [← IntermediateField.adjoin.finrank hint, htop, IntermediateField.finrank_top', ← hE.least,
      ← Polynomial.natDegree_map (f := algebraMap E F) (p := lift_to_zmod_p_pow), hF]
    rfl
  obtain ⟨q, hq⟩ := minpoly.dvd E η bounded_integral_power_and_root
  have hm0 : minpoly E η ≠ 0 := minpoly.ne_zero hint
  have zero_character_bounded_denominator : q ≠ 0 := by rintro rfl; exact h_height_nonneg (by rw [hq, mul_zero])
  have h_fourth_component_2 : q.natDegree = 0 := by
    have := congrArg Polynomial.natDegree hq
    rw [Polynomial.natDegree_mul hm0 zero_character_bounded_denominator] at this
    omega
  let _ : Algebra E L := ψ.toRingHom.toAlgebra
  have hmem : s ∈ (minpoly E η).aroots L := by
    rw [Polynomial.mem_aroots]
    refine ⟨hm0, ?_⟩
    have h1 := hs
    rw [← hL, hq, Polynomial.eq_C_of_natDegree_eq_zero h_fourth_component_2, Polynomial.map_mul,
      Polynomial.eval_mul, Polynomial.map_C, Polynomial.eval_C] at h1
    have hk : (ψ : E →+* L) (q.coeff 0) ≠ 0 := by
      rw [_root_.map_ne_zero]
      intro h0; apply zero_character_bounded_denominator
      rw [Polynomial.eq_C_of_natDegree_eq_zero h_fourth_component_2, h0, map_zero]
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    exact (mul_eq_zero.mp h1).resolve_right hk
  let σ' : E⟮η⟯ →ₐ[E] L := (algHomAdjoinIntegralEquiv E hint).symm ⟨s, hmem⟩
  let shift_property : F →ₐ[E] L := σ'.comp ((IntermediateField.equivOfEq htop).symm.toAlgHom.comp
    (IntermediateField.topEquiv (F := E) (E := F)).symm.toAlgHom)
  have d_sigma_property : ∀ g : E, shift_property (algebraMap E F g) = ψ g := fun g => shift_property.commutes g
  refine ⟨{ shift_property.toRingHom with commutes' := fun k => ?_ }, ?_, ?_⟩
  · change shift_property (algebraMap _ F k) = _
    rw [IsScalarTower.algebraMap_apply (PadicAlgCl p) E F, d_sigma_property]
    exact ψ.commutes k
  · change shift_property z = x
    rw [← hψ, ← d_sigma_property]
    rfl
  · change shift_property η = s
    have : ((IntermediateField.equivOfEq htop).symm.toAlgHom.comp
        (IntermediateField.topEquiv (F := E) (E := F)).symm.toAlgHom) η =
      AdjoinSimple.gen E η := rfl
    simp only [shift_property, AlgHom.comp_apply] at this ⊢
    rw [this]
    exact algHomAdjoinIntegralEquiv_symm_apply_gen E hint ⟨s, hmem⟩



def int_to_lex_pair_homomorphism : Multiplicative ℤ →* Multiplicative (ℝ ×ₗ ℤ) where
  toFun n := Multiplicative.ofAdd (toLex ((0 : ℝ), Multiplicative.toAdd n))
  map_one' := rfl
  map_mul' a b := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    ext <;> simp

theorem int_to_lex_pair_homomorphism_unfold (n : Multiplicative ℤ) :
    int_to_lex_pair_homomorphism n = Multiplicative.ofAdd (toLex ((0 : ℝ), Multiplicative.toAdd n)) := rfl

theorem int_to_lex_pair_strictly_monotone : StrictMono int_to_lex_pair_homomorphism := by
  intro a b h
  change Multiplicative.ofAdd (toLex ((0 : ℝ), Multiplicative.toAdd a)) <
    Multiplicative.ofAdd (toLex ((0 : ℝ), Multiplicative.toAdd b))
  rw [Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]
  exact Or.inr ⟨rfl, h⟩

def with_zero_int_to_gamma_homomorphism : WithZero (Multiplicative ℤ) →*₀ Γ := WithZero.map' int_to_lex_pair_homomorphism

theorem with_zero_int_to_gamma_monotone : Monotone with_zero_int_to_gamma_homomorphism :=
  WithZero.map'_mono int_to_lex_pair_strictly_monotone.monotone

theorem with_zero_int_to_gamma_strictly_monotone : StrictMono with_zero_int_to_gamma_homomorphism :=
  WithZero.map'_strictMono int_to_lex_pair_strictly_monotone

theorem with_zero_int_to_gamma_image_is_zero (x : WithZero (Multiplicative ℤ)) : log_cubed_bound (with_zero_int_to_gamma_homomorphism x) = 0 := by
  induction x using WithZero.expRecOn with
  | zero => simp [log_cubed_bound]
  | exp n =>
    simp [log_cubed_bound, with_zero_int_to_gamma_homomorphism, WithZero.exp, int_to_lex_pair_homomorphism_unfold]

theorem with_zero_exp_neg_index (n : ℤ) : valuation_int_part (with_zero_int_to_gamma_homomorphism (WithZero.exp n)) = -n := by
  simp [valuation_int_part, with_zero_int_to_gamma_homomorphism, WithZero.exp, int_to_lex_pair_homomorphism_unfold]

theorem valuation_existence_from_laurent_series {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {a t : PadicAlgCl p} (ht : ‖t‖ < 1)
    (σ : F →ₐ[PadicAlgCl p] LaurentSeries (PadicAlgCl p))
    (hz : σ z = algebraMap _ _ a +
      ((PowerSeries.X : PowerSeries (PadicAlgCl p)) : LaurentSeries (PadicAlgCl p)))
    (s : PowerSeries (PadicAlgCl p)) (hs : PowerSeries.constantCoeff s = t)
    (hη : σ η = (s : LaurentSeries (PadicAlgCl p))) :
    ∃ u : Valuation F Γ, residue_conditions z η a u := by
  let v : Valuation (LaurentSeries (PadicAlgCl p)) (WithZero (Multiplicative ℤ)) := Valued.v
  let u : Valuation F Γ := (v.map with_zero_int_to_gamma_homomorphism with_zero_int_to_gamma_monotone).comap (σ : F →+* _)
  have hu : ∀ g, u g = with_zero_int_to_gamma_homomorphism (v (σ g)) := fun g => rfl
  have hconst : ∀ c : PadicAlgCl p,
      algebraMap (PadicAlgCl p) (LaurentSeries (PadicAlgCl p)) c =
        ((PowerSeries.C c : PowerSeries (PadicAlgCl p)) : LaurentSeries (PadicAlgCl p)) := by
    intro c
    rfl
  have padic_val_bound : ∀ f : PowerSeries (PadicAlgCl p), v (f : LaurentSeries (PadicAlgCl p)) ≤ 1 := by
    intro f
    have := (LaurentSeries.intValuation_le_iff_coeff_lt_eq_zero (PadicAlgCl p) (d := 0) f).mpr
      (fun n hn => absurd hn (Nat.not_lt_zero n))
    simpa using this
  refine ⟨u, ⟨⟨fun g => ?_, fun c => ?_⟩, ?_, t, ht, ?_⟩⟩
  · rw [hu]; exact with_zero_int_to_gamma_image_is_zero _
  · rw [hu, AlgHom.commutes]
    by_cases hc : c = 0
    · subst hc; simp [valuation_int_part]
    · have h1 : v (algebraMap _ (LaurentSeries (PadicAlgCl p)) c) = 1 := by
        have ha := padic_val_bound (PowerSeries.C c)
        have hb := padic_val_bound (PowerSeries.C c⁻¹)
        rw [← hconst] at ha hb
        have hm : v (algebraMap _ (LaurentSeries (PadicAlgCl p)) c) *
            v (algebraMap _ (LaurentSeries (PadicAlgCl p)) c⁻¹) = 1 := by
          rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
        exact le_antisymm ha (by
          by_contra hlt'
          have hlt := not_le.mp hlt'
          have := mul_lt_one_of_lt_of_le hlt hb
          rw [hm] at this
          exact lt_irrefl _ this)
      rw [h1, ← WithZero.exp_zero, with_zero_exp_neg_index]
      simp
  · rw [hu, map_sub, hz, AlgHom.commutes, add_sub_cancel_left]
    have : v ((PowerSeries.X : PowerSeries (PadicAlgCl p)) : LaurentSeries (PadicAlgCl p)) =
        WithZero.exp (-1) := by
      simpa using LaurentSeries.valuation_X_pow (PadicAlgCl p) 1
    rw [this, with_zero_exp_neg_index]
    simp
  · rw [hu, map_sub, hη, AlgHom.commutes, hconst, ← map_sub]
    have boolean_component_weight : v (((s - PowerSeries.C t : PowerSeries (PadicAlgCl p)) :
        LaurentSeries (PadicAlgCl p))) ≤ WithZero.exp (-(1 : ℕ) : ℤ) := by
      rw [LaurentSeries.intValuation_le_iff_coeff_lt_eq_zero]
      intro n hn
      obtain rfl : n = 0 := by omega
      simp [hs]
    calc with_zero_int_to_gamma_homomorphism (v _) ≤ with_zero_int_to_gamma_homomorphism (WithZero.exp (-(1 : ℕ) : ℤ)) :=
          with_zero_int_to_gamma_monotone boolean_component_weight
      _ < with_zero_int_to_gamma_homomorphism 1 := with_zero_int_to_gamma_strictly_monotone (by
          rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num)
      _ = 1 := map_one _


theorem constant_plus_X_transcendental {p : ℕ} [Fact p.Prime] (a : PadicAlgCl p) :
    Transcendental (PadicAlgCl p)
      (((PowerSeries.C a + PowerSeries.X : PowerSeries (PadicAlgCl p))) :
        LaurentSeries (PadicAlgCl p)) := by
  rw [transcendental_iff_injective]
  let φ : (PadicAlgCl p)[X] →ₐ[PadicAlgCl p] LaurentSeries (PadicAlgCl p) :=
    ({ HahnSeries.ofPowerSeries ℤ (PadicAlgCl p) with commutes' := fun k => rfl } :
      PowerSeries (PadicAlgCl p) →ₐ[PadicAlgCl p] LaurentSeries (PadicAlgCl p)).comp
      (Polynomial.coeToPowerSeries.algHom (PadicAlgCl p))
  have key : ∀ P : (PadicAlgCl p)[X], aeval (((PowerSeries.C a + PowerSeries.X :
      PowerSeries (PadicAlgCl p))) : LaurentSeries (PadicAlgCl p)) P = φ (P.comp (X + C a)) := by
    intro P
    rw [Polynomial.comp_eq_aeval, ← Polynomial.aeval_algHom_apply]
    congr 1
    simp [φ, add_comm]
  intro P Q h
  rw [key, key] at h
  have h2 : P.comp (X + C a) = Q.comp (X + C a) :=
    Polynomial.coe_injective (PadicAlgCl p) (HahnSeries.ofPowerSeries_injective h)
  have h3 := congrArg (fun R : (PadicAlgCl p)[X] => R.comp (X - C a)) h2
  simpa [Polynomial.comp_assoc] using h3

theorem valuation_existence_from_approximation_data {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : minimal_polynomial_condition_valuation_derivation_framework z c η Φ) {a : PadicAlgCl p} (ha : stabilized_up_to_n c a) : ∃ u : Valuation F Γ, residue_conditions z η a u := by
  obtain ⟨imaginary_part_inequality, hca⟩ := ha
  have hy : ‖c / a‖ < 1 := by
    rcases hca with rfl | hlt
    · simp
    · have ha0 : 0 < ‖a‖ := lt_of_le_of_lt (norm_nonneg c) hlt
      rw [norm_div, div_lt_one ha0]
      exact hlt
  obtain ⟨t, ht, hgt, hdt⟩ := exists_simple_root_of_poly_X_minus_aeval hE.int hE.zero hE.one imaginary_part_inequality hy
  let A : PowerSeries (PadicAlgCl p) := PowerSeries.C a + PowerSeries.X
  let B : PowerSeries (PadicAlgCl p) := PowerSeries.C c * A⁻¹
  let G := poly_X_minus_aeval Φ A B
  have h_poly_coeff_nonneg : PowerSeries.constantCoeff A = a := by simp [A]
  let κ : PowerSeries (PadicAlgCl p) →ₐ[PadicAlgCl p] PadicAlgCl p :=
    { PowerSeries.constantCoeff with commutes' := fun k => by simp }
  have hG : G.map PowerSeries.constantCoeff = poly_X_minus_aeval Φ a (c / a) := by
    refine (poly_X_minus_aeval_map_compat κ Φ A B).trans ?_
    congr 1
    change PowerSeries.constantCoeff (PowerSeries.C c * A⁻¹) = c / a
    rw [map_mul, PowerSeries.constantCoeff_inv, h_poly_coeff_nonneg, PowerSeries.constantCoeff_C, div_eq_mul_inv]
  obtain ⟨s, hs0, hsG⟩ := hensel_lemma_simple_root_lift (G := G) (t := t) (by rw [hG]; exact hgt)
    (by rw [hG]; exact hdt)
  let ι' : PowerSeries (PadicAlgCl p) →ₐ[PadicAlgCl p] LaurentSeries (PadicAlgCl p) :=
    { HahnSeries.ofPowerSeries ℤ (PadicAlgCl p) with commutes' := fun k => rfl }
  have h_alg_indep_basis : ι' B = algebraMap _ _ c / ι' A := by
    rcases hca with rfl | hlt
    · simp [B]
    · have ha0 : a ≠ 0 := by
        rintro rfl
        rw [norm_zero] at hlt
        exact absurd hlt (not_lt.mpr (norm_nonneg c))
      have exp_cancel : A * A⁻¹ = 1 := PowerSeries.mul_inv_cancel A (by rw [h_poly_coeff_nonneg]; exact ha0)
      have h_algebra_map_id : ι' A ≠ 0 := by
        intro h0
        have h1 := congrArg ι' exp_cancel
        rw [map_mul, h0, zero_mul, map_one] at h1
        exact zero_ne_one h1
      rw [eq_div_iff h_algebra_map_id, show B = PowerSeries.C c * A⁻¹ from rfl, map_mul, mul_assoc, ← map_mul,
        mul_comm A⁻¹, exp_cancel, map_one, mul_one]
      rfl
  have bound_result : G.map (ι' : PowerSeries (PadicAlgCl p) →+* _) =
      poly_X_minus_aeval Φ (ι' A) (algebraMap _ _ c / ι' A) := by
    rw [poly_X_minus_aeval_map_compat, h_alg_indep_basis]
  have hsL : (poly_X_minus_aeval Φ (ι' A) (algebraMap _ _ c / ι' A)).eval (ι' s) = 0 := by
    rw [← bound_result, Polynomial.eval_map]
    change Polynomial.eval₂ (ι' : PowerSeries (PadicAlgCl p) →+* LaurentSeries (PadicAlgCl p))
      ((ι' : PowerSeries (PadicAlgCl p) →+* LaurentSeries (PadicAlgCl p)) s) G = 0
    rw [Polynomial.eval₂_at_apply, hsG, map_zero]
  have kernel_nonzero_3 : poly_X_minus_aeval Φ (ι' A) (algebraMap _ _ c / ι' A) ≠ 0 := by
    rw [← bound_result]
    intro h0
    apply hdt
    have hinj : Function.Injective
        (ι' : PowerSeries (PadicAlgCl p) →+* LaurentSeries (PadicAlgCl p)) :=
      HahnSeries.ofPowerSeries_injective
    have h_min_spec : G = 0 := Polynomial.map_injective _ hinj (by rw [h0, Polynomial.map_zero])
    rw [← hG, h_min_spec]
    simp
  obtain ⟨σ, h_sigma_cond, h_sigma_eta⟩ := transcendental_embedding_existence hE (constant_plus_X_transcendental a) kernel_nonzero_3 hsL
  refine valuation_existence_from_laurent_series ht σ ?_ s hs0 h_sigma_eta
  rw [h_sigma_cond]
  change HahnSeries.ofPowerSeries ℤ _ (PowerSeries.C a + PowerSeries.X) = _
  rw [map_add]
  rfl

theorem unit_with_zero_val_and_offset_eq_one {γ : Γ} (h0 : γ ≠ 0) (hl : log_cubed_bound γ = 0) (ho : valuation_int_part γ = 0) : γ = 1 := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [log_cubed_bound, valuation_int_part, dif_neg h0, WithZero.unzero_coe] at hl ho
  have h2 : (ofLex (Multiplicative.toAdd g)).2 = 0 := by omega
  have : Multiplicative.toAdd g = toLex (0, 0) := by
    rw [← toLex_ofLex (Multiplicative.toAdd g)]; congr 1; ext <;> simp [hl, h2]
  have : g = 1 := by
    rw [← ofAdd_toAdd g, this]; rfl
  rw [this]; rfl

theorem unit_with_zero_val_repr {γ : Γ} (h0 : γ ≠ 0) (hl : log_cubed_bound γ = 0) :
    γ = ((Multiplicative.ofAdd (toLex ((0 : ℝ), -valuation_int_part γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [log_cubed_bound, valuation_int_part, dif_neg h0, WithZero.unzero_coe] at hl ⊢
  congr 1
  rw [← ofAdd_toAdd g]
  congr 1
  rw [← toLex_ofLex (Multiplicative.toAdd g)]
  simp [← hl]

theorem zero_val_order_iff_int_lt (a b : ℤ) :
    ((Multiplicative.ofAdd (toLex ((0 : ℝ), a)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) <
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), b)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ↔ a < b := by
  rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]
  simp

theorem zero_val_pow_eq_mul_int (a : ℤ) (N : ℕ) :
    ((Multiplicative.ofAdd (toLex ((0 : ℝ), a)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ^ N =
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), N * a)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  induction N with
  | zero => simp; rfl
  | succ n ih =>
    rw [pow_succ, ih, ← WithZero.coe_mul, ← ofAdd_add]
    congr 2
    push_cast
    rw [add_mul, one_mul, ← toLex_add, Prod.mk_add_mk, add_zero]

theorem unit_with_zero_val_and_one_offset_lt_one {γ : Γ} (hl : log_cubed_bound γ = 0) (ho : valuation_int_part γ = 1) : γ < 1 := by
  have h0 : γ ≠ 0 := by rintro rfl; simp [valuation_int_part] at ho
  rw [unit_with_zero_val_repr h0 hl, ho]
  have : (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [this, zero_val_order_iff_int_lt]
  norm_num

theorem zero_val_lt_one_archimedean {γ δ : Γ} (hγ : log_cubed_bound γ = 0) (hδ : log_cubed_bound δ = 0) (h_delta_nonneg : δ ≠ 0) (h1 : γ < 1) :
    ∃ N : ℕ, γ ^ N < δ := by
  by_cases h_diag_bound : γ = 0
  · exact ⟨1, by rw [h_diag_bound, pow_one]; exact zero_lt_iff.mpr h_delta_nonneg⟩
  rw [unit_with_zero_val_repr h_diag_bound hγ] at h1 ⊢
  rw [unit_with_zero_val_repr h_delta_nonneg hδ]
  have : (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [this, zero_val_order_iff_int_lt] at h1
  refine ⟨(valuation_int_part δ).natAbs + 1, ?_⟩
  rw [zero_val_pow_eq_mul_int, zero_val_order_iff_int_lt]
  push_cast
  have hk : 1 ≤ valuation_int_part γ := by omega
  have h3 := abs_nonneg (valuation_int_part δ)
  have h4 := le_abs_self (valuation_int_part δ)
  nlinarith [mul_nonneg (add_nonneg h3 zero_le_one) (sub_nonneg.mpr hk)]

theorem mvpol_aeval_valuation_bound {σ R L Γ₀ : Type*} [CommRing R] [CommRing L] [Algebra R L]
    [LinearOrderedCommMonoidWithZero Γ₀] (v : Valuation L Γ₀)
    (hR : ∀ s : R, v (algebraMap R L s) ≤ 1) (X Y : σ → L) (hX : ∀ i, v (X i) ≤ 1)
    (hY : ∀ i, v (Y i) ≤ 1) (ε : Γ₀) (h : ∀ i, v (X i - Y i) ≤ ε) (P : MvPolynomial σ R) :
    v (MvPolynomial.aeval X P) ≤ 1 ∧ v (MvPolynomial.aeval Y P) ≤ 1 ∧
      v (MvPolynomial.aeval X P - MvPolynomial.aeval Y P) ≤ ε := by
  induction P using MvPolynomial.induction_on with
  | C s => simp only [MvPolynomial.aeval_C, sub_self, map_zero]; exact ⟨hR s, hR s, zero_le'⟩
  | add P Q hP hQ =>
    simp only [map_add]
    refine ⟨(v.map_add _ _).trans (max_le hP.1 hQ.1), (v.map_add _ _).trans (max_le hP.2.1 hQ.2.1),
      ?_⟩
    rw [add_sub_add_comm]
    exact (v.map_add _ _).trans (max_le hP.2.2 hQ.2.2)
  | mul_X P i hP =>
    simp only [map_mul, MvPolynomial.aeval_X]
    refine ⟨?_, ?_, ?_⟩
    · simpa using mul_le_mul' hP.1 (hX i)
    · simpa using mul_le_mul' hP.2.1 (hY i)
    · have e : MvPolynomial.aeval X P * X i - MvPolynomial.aeval Y P * Y i =
          (MvPolynomial.aeval X P - MvPolynomial.aeval Y P) * X i +
            MvPolynomial.aeval Y P * (X i - Y i) := by ring
      rw [e]
      refine (v.map_add _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
      · simpa using mul_le_mul' hP.2.2 (hX i)
      · simpa using mul_le_mul' hP.2.1 (h i)

theorem univ_poly_aeval_valuation_bound {R L Γ₀ : Type*} [CommRing R] [CommRing L] [Algebra R L]
    [LinearOrderedCommMonoidWithZero Γ₀] (v : Valuation L Γ₀)
    (hR : ∀ s : R, v (algebraMap R L s) ≤ 1) (x y : L) (hx : v x ≤ 1) (hy : v y ≤ 1)
    (P : R[X]) : v (aeval x P) ≤ 1 ∧ v (aeval y P) ≤ 1 ∧ v (aeval x P - aeval y P) ≤ v (x - y) := by
  induction P using Polynomial.induction_on with
  | C s => simp only [aeval_C, sub_self, map_zero]; exact ⟨hR s, hR s, zero_le'⟩
  | add P Q hP hQ =>
    simp only [map_add]
    refine ⟨(v.map_add _ _).trans (max_le hP.1 hQ.1), (v.map_add _ _).trans (max_le hP.2.1 hQ.2.1),
      ?_⟩
    rw [add_sub_add_comm]
    exact (v.map_add _ _).trans (max_le hP.2.2 hQ.2.2)
  | monomial n s hP =>
    have e : ∀ u : L, aeval u (C s * X ^ (n + 1)) = aeval u (C s * X ^ n) * u := by
      intro u; simp [pow_succ, mul_assoc]
    rw [e x, e y]
    refine ⟨?_, ?_, ?_⟩
    · simpa using mul_le_mul' hP.1 hx
    · simpa using mul_le_mul' hP.2.1 hy
    · have e2 : aeval x (C s * X ^ n) * x - aeval y (C s * X ^ n) * y =
          (aeval x (C s * X ^ n) - aeval y (C s * X ^ n)) * x +
            aeval y (C s * X ^ n) * (x - y) := by
        ring
      rw [e2]
      refine (v.map_add _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
      · exact (mul_le_mul' hP.2.2 hx).trans (by rw [mul_one])
      · exact (mul_le_mul' hP.2.1 le_rfl).trans (by rw [one_mul])

theorem aeval_algebraMap_eq_eval {σ R L : Type*} [CommRing R] [CommRing L] [Algebra R L] (Z : σ → R)
    (P : MvPolynomial σ R) :
    MvPolynomial.aeval (fun i => algebraMap R L (Z i)) P =
      algebraMap R L (MvPolynomial.eval Z P) := by
  have := MvPolynomial.aeval_algebraMap_apply L Z P
  simpa [Function.comp_def, MvPolynomial.coe_aeval_eq_eval] using this

theorem three_var_aeval_derivative_approximation {R L Γ₀ : Type*} [CommRing R] [CommRing L] [Algebra R L]
    [LinearOrderedCommMonoidWithZero Γ₀] (v : Valuation L Γ₀)
    (hR : ∀ s : R, v (algebraMap R L s) ≤ 1) (X Y : Fin 3 → L) (Z : Fin 3 → R)
    (hX : ∀ i, v (X i) ≤ 1) (hY : ∀ i, v (Y i) ≤ 1) (hXY : ∀ i, i ≠ 2 → X i = Y i) (ε : Γ₀)
    (hXZ : ∀ i, v (X i - algebraMap R L (Z i)) ≤ ε) (map_eq_target : ∀ i, v (Y i - algebraMap R L (Z i)) ≤ ε)
    (P : MvPolynomial (Fin 3) R) :
    v (MvPolynomial.aeval X P - MvPolynomial.aeval Y P -
      (X 2 - Y 2) * algebraMap R L (MvPolynomial.eval Z (MvPolynomial.pderiv 2 P))) ≤
      v (X 2 - Y 2) * ε := by
  have morphism_evaluation_at_points : ∀ i, v (algebraMap R L (Z i)) ≤ 1 := fun i => hR _
  induction P using MvPolynomial.induction_on with
  | C s => simp
  | add P Q hP hQ =>
    have e : MvPolynomial.aeval X (P + Q) - MvPolynomial.aeval Y (P + Q) -
        (X 2 - Y 2) * algebraMap R L (MvPolynomial.eval Z (MvPolynomial.pderiv 2 (P + Q))) =
        (MvPolynomial.aeval X P - MvPolynomial.aeval Y P -
          (X 2 - Y 2) * algebraMap R L (MvPolynomial.eval Z (MvPolynomial.pderiv 2 P))) +
        (MvPolynomial.aeval X Q - MvPolynomial.aeval Y Q -
          (X 2 - Y 2) * algebraMap R L (MvPolynomial.eval Z (MvPolynomial.pderiv 2 Q))) := by
      simp only [map_add]; ring
    rw [e]
    exact (v.map_add _ _).trans (max_le hP hQ)
  | mul_X P j hP =>
    have h_diag := (mvpol_aeval_valuation_bound v hR Y (fun i => algebraMap R L (Z i)) hY morphism_evaluation_at_points ε map_eq_target P).2.2
    rw [aeval_algebraMap_eq_eval] at h_diag
    have hp' := hR (MvPolynomial.eval Z (MvPolynomial.pderiv 2 P))
    rcases eq_or_ne j 2 with rfl | hj
    · have e : MvPolynomial.aeval X (P * MvPolynomial.X 2) -
          MvPolynomial.aeval Y (P * MvPolynomial.X 2) - (X 2 - Y 2) *
            algebraMap R L (MvPolynomial.eval Z (MvPolynomial.pderiv 2 (P * MvPolynomial.X 2))) =
          (MvPolynomial.aeval X P - MvPolynomial.aeval Y P -
            (X 2 - Y 2) * algebraMap R L (MvPolynomial.eval Z (MvPolynomial.pderiv 2 P))) * X 2 +
          (X 2 - Y 2) * algebraMap R L (MvPolynomial.eval Z (MvPolynomial.pderiv 2 P)) *
            (X 2 - algebraMap R L (Z 2)) +
          (X 2 - Y 2) * (MvPolynomial.aeval Y P - algebraMap R L (MvPolynomial.eval Z P)) := by
        simp only [Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_eq_same, smul_eq_mul,
          map_add, map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, map_one]
        ring
      rw [e]
      refine (v.map_add _ _).trans (max_le ((v.map_add _ _).trans (max_le ?_ ?_)) ?_) <;>
        simp only [map_mul]
      · exact (mul_le_mul' hP (hX 2)).trans (by rw [mul_one])
      · exact (mul_le_mul' (mul_le_mul' le_rfl hp') (hXZ 2)).trans (by rw [mul_one])
      · exact mul_le_mul' le_rfl h_diag
    · have witt_vector_exists_2 := hXY j hj
      have e : MvPolynomial.aeval X (P * MvPolynomial.X j) -
          MvPolynomial.aeval Y (P * MvPolynomial.X j) - (X 2 - Y 2) *
            algebraMap R L (MvPolynomial.eval Z (MvPolynomial.pderiv 2 (P * MvPolynomial.X j))) =
          (MvPolynomial.aeval X P - MvPolynomial.aeval Y P -
            (X 2 - Y 2) * algebraMap R L (MvPolynomial.eval Z (MvPolynomial.pderiv 2 P))) * X j +
          (X 2 - Y 2) * algebraMap R L (MvPolynomial.eval Z (MvPolynomial.pderiv 2 P)) *
            (X j - algebraMap R L (Z j)) := by
        simp only [Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_eq_of_ne hj, smul_eq_mul,
          map_add, map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, map_zero, mul_zero, zero_add]
        rw [← witt_vector_exists_2]
        ring
      rw [e]
      refine (v.map_add _ _).trans (max_le ?_ ?_) <;> simp only [map_mul]
      · exact (mul_le_mul' hP (hX j)).trans (by rw [mul_one])
      · exact (mul_le_mul' (mul_le_mul' le_rfl hp') (hXZ j)).trans (by rw [mul_one])

theorem pderiv_coeff_valuation_bound {R L Γ₀ : Type*} [CommRing R] [CommRing L] [Algebra R L]
    [LinearOrderedCommMonoidWithZero Γ₀] (v : Valuation L Γ₀)
    (hR : ∀ s : R, v (algebraMap R L s) ≤ 1) (X : Fin 3 → L) (ε : Γ₀) (hε : ε ≤ 1)
    (hX : ∀ i, v (X i) ≤ ε) (P : MvPolynomial (Fin 3) R) :
    v (MvPolynomial.aeval X (MvPolynomial.pderiv 2 P) -
      algebraMap R L (P.coeff (Finsupp.single 2 1))) ≤ ε := by
  have hX1 : ∀ i, v (X i) ≤ 1 := fun i => (hX i).trans hε
  induction P using MvPolynomial.induction_on with
  | C s =>
    have h0 : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single 2 1 := (Finsupp.single_ne_zero.mpr one_ne_zero).symm
    simp [MvPolynomial.coeff_C, h0]
  | add P Q hP hQ =>
    simp only [map_add, MvPolynomial.coeff_add]
    rw [add_sub_add_comm]
    exact (v.map_add _ _).trans (max_le hP hQ)
  | mul_X P j _ =>
    have hd := (mvpol_aeval_valuation_bound v hR X X hX1 hX1 1 (fun _ => by simp) (MvPolynomial.pderiv 2 P)).1
    rw [MvPolynomial.coeff_mul_X']
    rcases eq_or_ne j 2 with rfl | hj
    · have h0 := (mvpol_aeval_valuation_bound v hR X 0 hX1 (fun _ => by simp) ε
        (fun i => by simpa using hX i) P).2.2
      rw [MvPolynomial.aeval_zero] at h0
      have e : MvPolynomial.aeval X (MvPolynomial.pderiv 2 (P * MvPolynomial.X 2)) -
          algebraMap R L (if (2 : Fin 3) ∈ (Finsupp.single (2 : Fin 3) 1).support then
            P.coeff (Finsupp.single 2 1 - Finsupp.single 2 1) else 0) =
          (MvPolynomial.aeval X P - algebraMap R L (MvPolynomial.constantCoeff P)) +
            X 2 * MvPolynomial.aeval X (MvPolynomial.pderiv 2 P) := by
        simp [Derivation.leibniz, MvPolynomial.pderiv_X, MvPolynomial.constantCoeff_eq]
        ring
      rw [e]
      refine (v.map_add _ _).trans (max_le h0 ?_)
      rw [map_mul]
      exact (mul_le_mul' (hX 2) hd).trans (by rw [mul_one])
    · have e : MvPolynomial.aeval X (MvPolynomial.pderiv 2 (P * MvPolynomial.X j)) -
          algebraMap R L (if j ∈ (Finsupp.single (2 : Fin 3) 1).support then
            P.coeff (Finsupp.single 2 1 - Finsupp.single j 1) else 0) =
            X j * MvPolynomial.aeval X (MvPolynomial.pderiv 2 P) := by
        have : j ∉ (Finsupp.single (2 : Fin 3) 1).support := by
          simp [Finsupp.mem_support_iff, Finsupp.single_apply, Ne.symm hj, hj]
        simp [Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_eq_of_ne hj, this, hj]
      rw [e, map_mul]
      exact (mul_le_mul' (hX j) hd).trans (by rw [mul_one])

theorem hensel_lemma_iteration_convergence {K F Γ₀ : Type*} [Field K] [Field F] [Algebra K F]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
    (hK : ∀ s : K, v (algebraMap K F s) ≤ 1) (hK1 : ∀ s : K, s ≠ 0 → v (algebraMap K F s) = 1)
    (Φ : MvPolynomial (Fin 3) K) (z w η : F) (a b t : K) (hz : v z ≤ 1) (hw : v w ≤ 1)
    (hwb : v (w - algebraMap K F b) ≤ v (z - algebraMap K F a))
    (hε : v (z - algebraMap K F a) < 1)
    (hη : η = MvPolynomial.aeval ![z, w, η] Φ) (ht : t = MvPolynomial.eval ![a, b, t] Φ)
    (hd : 1 - MvPolynomial.eval ![a, b, t] (MvPolynomial.pderiv 2 Φ) ≠ 0)
    (h_eta_bound_3 : v (η - algebraMap K F t) < 1) (x : ℕ → F) (hx0 : x 0 = algebraMap K F t)
    (hxs : ∀ k, x (k + 1) = x k - (x k - MvPolynomial.aeval ![z, w, x k] Φ) /
      algebraMap K F (1 - MvPolynomial.eval ![a, b, t] (MvPolynomial.pderiv 2 Φ))) :
    ∀ N : ℕ, v (η - x N) ≤ v (z - algebraMap K F a) ^ (N + 1) := by
  obtain ⟨ε, set_eps⟩ : ∃ ε, ε = v (z - algebraMap K F a) := ⟨_, rfl⟩
  rw [← set_eps] at hwb hε ⊢
  obtain ⟨q, hq⟩ : ∃ q, q = MvPolynomial.eval ![a, b, t] (MvPolynomial.pderiv 2 Φ) := ⟨_, rfl⟩
  rw [← hq] at hd hxs
  have hD : v (algebraMap K F (1 - q)) = 1 := hK1 _ hd
  have hD0 : algebraMap K F (1 - q) ≠ 0 := by
    intro h; rw [h, map_zero] at hD; exact zero_ne_one hD
  have hD' : algebraMap K F (1 - q) = 1 - algebraMap K F q := by rw [map_sub, map_one]
  have h_lift_root : v η ≤ 1 := by
    have : η = (η - algebraMap K F t) + algebraMap K F t := by ring
    rw [this]; exact (v.map_add _ _).trans (max_le h_eta_bound_3.le (hK t))
  have iota_algebra_map := congrArg (algebraMap K F) ht
  have mixed_sub : v (η - algebraMap K F t) ≤ ε := by
    obtain ⟨e, he⟩ : ∃ e, e = v (η - algebraMap K F t) := ⟨_, rfl⟩
    rw [← he] at h_eta_bound_3 ⊢
    have epsilon_minus_one_mem : max ε e < 1 := max_lt hε h_eta_bound_3
    have h3 := three_var_aeval_derivative_approximation v hK ![z, w, η] ![z, w, algebraMap K F t] ![a, b, t]
      (by intro i; fin_cases i <;> simp [hz, hw, h_lift_root])
      (by intro i; fin_cases i <;> simp [hz, hw, hK])
      (by intro i hi; fin_cases i <;> first | rfl | exact absurd rfl hi) (max ε e)
      (by intro i; fin_cases i <;> simp [← set_eps, ← he, hwb.trans (le_max_left _ _)])
      (by intro i; fin_cases i <;> simp [← set_eps, hwb.trans (le_max_left _ _)]) Φ
    change v (MvPolynomial.aeval ![z, w, η] Φ - MvPolynomial.aeval ![z, w, algebraMap K F t] Φ -
      (η - algebraMap K F t) * algebraMap K F
        (MvPolynomial.eval ![a, b, t] (MvPolynomial.pderiv 2 Φ))) ≤
        v (η - algebraMap K F t) * max ε e at h3
    rw [← hq, ← he] at h3
    have hl := (mvpol_aeval_valuation_bound v hK ![z, w, algebraMap K F t]
      (fun i => algebraMap K F (![a, b, t] i))
      (by intro i; fin_cases i <;> simp [hz, hw, hK]) (fun i => hK _) ε
      (by intro i; fin_cases i <;> simp [← set_eps, hwb]) Φ).2.2
    rw [aeval_algebraMap_eq_eval] at hl
    have key : (η - algebraMap K F t) * algebraMap K F (1 - q) =
        (MvPolynomial.aeval ![z, w, η] Φ - MvPolynomial.aeval ![z, w, algebraMap K F t] Φ -
          (η - algebraMap K F t) * algebraMap K F q) +
        (MvPolynomial.aeval ![z, w, algebraMap K F t] Φ -
          algebraMap K F (MvPolynomial.eval ![a, b, t] Φ)) := by
      rw [hD']; linear_combination hη - iota_algebra_map
    have hb : e ≤ max (e * max ε e) ε := by
      have := congrArg v key
      rw [map_mul, hD, mul_one] at this
      rw [← he] at this
      exact this.le.trans ((v.map_add _ _).trans (max_le_max h3 hl))
    by_contra kernel_nonzero_3
    push_neg at kernel_nonzero_3
    have hpos : 0 < e := lt_of_le_of_lt zero_le' kernel_nonzero_3
    rcases le_max_iff.mp hb with h | h
    · exact absurd h (not_le.mpr (mul_lt_of_lt_one_right hpos epsilon_minus_one_mem))
    · exact absurd h (not_le.mpr kernel_nonzero_3)
  intro N
  induction N with
  | zero => rw [hx0, zero_add, pow_one]; exact mixed_sub
  | succ k ih =>
    have h_eps_bound : ε ^ (k + 1) ≤ ε := pow_le_of_le_one zero_le' hε.le (Nat.succ_ne_zero k)
    have hxk : v (x k - algebraMap K F t) ≤ ε := by
      have : x k - algebraMap K F t = -(η - x k) + (η - algebraMap K F t) := by ring
      rw [this]
      exact (v.map_add _ _).trans (max_le (by rw [v.map_neg]; exact ih.trans h_eps_bound) mixed_sub)
    have v_xk_le_one : v (x k) ≤ 1 := by
      have : x k = (x k - algebraMap K F t) + algebraMap K F t := by ring
      rw [this]; exact (v.map_add _ _).trans (max_le (hxk.trans hε.le) (hK t))
    have h3 := three_var_aeval_derivative_approximation v hK ![z, w, η] ![z, w, x k] ![a, b, t]
      (by intro i; fin_cases i <;> simp [hz, hw, h_lift_root])
      (by intro i; fin_cases i <;> simp [hz, hw, v_xk_le_one])
      (by intro i hi; fin_cases i <;> first | rfl | exact absurd rfl hi) ε
      (by intro i; fin_cases i <;> simp [← set_eps, hwb, mixed_sub])
      (by intro i; fin_cases i <;> simp [← set_eps, hwb, hxk]) Φ
    change v (MvPolynomial.aeval ![z, w, η] Φ - MvPolynomial.aeval ![z, w, x k] Φ -
      (η - x k) * algebraMap K F
        (MvPolynomial.eval ![a, b, t] (MvPolynomial.pderiv 2 Φ))) ≤ v (η - x k) * ε at h3
    rw [← hq] at h3
    have e1 : (x k - MvPolynomial.aeval ![z, w, x k] Φ) / algebraMap K F (1 - q) *
        algebraMap K F (1 - q) = x k - MvPolynomial.aeval ![z, w, x k] Φ := div_mul_cancel₀ _ hD0
    have key : (η - x (k + 1)) * algebraMap K F (1 - q) =
        MvPolynomial.aeval ![z, w, η] Φ - MvPolynomial.aeval ![z, w, x k] Φ -
          (η - x k) * algebraMap K F q := by
      rw [hxs k]
      linear_combination e1 + (η - x k) * hD' + hη
    have := congrArg v key
    rw [map_mul, hD, mul_one] at this
    rw [this, pow_succ]
    exact h3.trans (mul_le_mul' ih le_rfl)

theorem padic_algcl_valuation_eq_norm {p : ℕ} [Fact p.Prime] (x : PadicAlgCl p) :
    ((NormedField.valuation x : NNReal) : ℝ) = ‖x‖ := by
  rw [NormedField.valuation_apply, coe_nnnorm]

theorem unit_ball_mvpolynomial_lifting {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hint : ∀ m, ‖Φ.coeff m‖ ≤ 1) :
    ∃ Ψ : MvPolynomial (Fin 3) (NormedField.valuation (K := PadicAlgCl p)).valuationSubring,
      MvPolynomial.map (algebraMap _ (PadicAlgCl p)) Ψ = Φ := by
  have : Φ ∈ Set.range (MvPolynomial.map (algebraMap
      (NormedField.valuation (K := PadicAlgCl p)).valuationSubring (PadicAlgCl p))) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro s hs
    obtain ⟨m, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hs
    refine ⟨⟨Φ.coeff m, ?_⟩, rfl⟩
    rw [Valuation.mem_valuationSubring_iff, ← NNReal.coe_le_coe, padic_algcl_valuation_eq_norm, NNReal.coe_one]
    exact hint m
  exact this

theorem pderiv_eval_norm_lt_one {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hint : ∀ m, ‖Φ.coeff m‖ ≤ 1) (house_one_le_one_house_function_and_theta_polynomials : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1)
    {a b t : PadicAlgCl p} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (ht : ‖t‖ < 1) :
    ‖MvPolynomial.eval ![a, b, t] (MvPolynomial.pderiv 2 Φ)‖ < 1 := by
  have valuation_lt_one_preserved_valuation_transcendence_basis_3 : ∀ x : PadicAlgCl p, ‖x‖ < 1 → NormedField.valuation x < 1 := fun x hx => by
    rw [← NNReal.coe_lt_coe, padic_algcl_valuation_eq_norm, NNReal.coe_one]; exact hx
  obtain ⟨Ψ, rfl⟩ := unit_ball_mvpolynomial_lifting Φ hint
  have hR : ∀ s : (NormedField.valuation (K := PadicAlgCl p)).valuationSubring,
      NormedField.valuation (algebraMap _ (PadicAlgCl p) s) ≤ 1 :=
    fun s => (Valuation.mem_valuationSubring_iff _ _).mp s.2
  set ε := max (NormedField.valuation a) (max (NormedField.valuation b) (NormedField.valuation t))
  have hε : ε < 1 := max_lt (valuation_lt_one_preserved_valuation_transcendence_basis_3 a ha) (max_lt (valuation_lt_one_preserved_valuation_transcendence_basis_3 b hb) (valuation_lt_one_preserved_valuation_transcendence_basis_3 t ht))
  have h := pderiv_coeff_valuation_bound NormedField.valuation hR ![a, b, t] ε hε.le
    (by intro i; fin_cases i <;> simp [ε]) Ψ
  rw [MvPolynomial.coeff_map] at house_one_le_one_house_function_and_theta_polynomials
  rw [MvPolynomial.pderiv_map, MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
  have hc := valuation_lt_one_preserved_valuation_transcendence_basis_3 _ house_one_le_one_house_function_and_theta_polynomials
  have : NormedField.valuation (MvPolynomial.aeval ![a, b, t] (MvPolynomial.pderiv 2 Ψ)) < 1 := by
    have e : MvPolynomial.aeval ![a, b, t] (MvPolynomial.pderiv 2 Ψ) =
        (MvPolynomial.aeval ![a, b, t] (MvPolynomial.pderiv 2 Ψ) -
          algebraMap _ (PadicAlgCl p) (Ψ.coeff (Finsupp.single 2 1))) +
          algebraMap _ (PadicAlgCl p) (Ψ.coeff (Finsupp.single 2 1)) := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (h.trans_lt hε) hc)
  rw [← NNReal.coe_lt_coe, padic_algcl_valuation_eq_norm, NNReal.coe_one] at this
  exact this

theorem fixed_point_uniqueness_small_norm {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hint : ∀ m, ‖Φ.coeff m‖ ≤ 1) (house_one_le_one_house_function_and_theta_polynomials : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1)
    {a b t t' : PadicAlgCl p} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (ht : ‖t‖ < 1) (ht' : ‖t'‖ < 1)
    (h : t = MvPolynomial.eval ![a, b, t] Φ) (h' : t' = MvPolynomial.eval ![a, b, t'] Φ) :
    t = t' := by
  have valuation_lt_one_preserved_valuation_transcendence_basis_3 : ∀ x : PadicAlgCl p, ‖x‖ < 1 → NormedField.valuation x < 1 := fun x hx => by
    rw [← NNReal.coe_lt_coe, padic_algcl_valuation_eq_norm, NNReal.coe_one]; exact hx
  have hq := valuation_lt_one_preserved_valuation_transcendence_basis_3 _ (pderiv_eval_norm_lt_one Φ hint house_one_le_one_house_function_and_theta_polynomials ha hb ht')
  obtain ⟨Ψ, rfl⟩ := unit_ball_mvpolynomial_lifting Φ hint
  have hR : ∀ s : (NormedField.valuation (K := PadicAlgCl p)).valuationSubring,
      NormedField.valuation (algebraMap _ (PadicAlgCl p) s) ≤ 1 :=
    fun s => (Valuation.mem_valuationSubring_iff _ _).mp s.2
  have mem : ∀ x : PadicAlgCl p, ‖x‖ < 1 →
      x ∈ (NormedField.valuation (K := PadicAlgCl p)).valuationSubring := fun x hx =>
    (Valuation.mem_valuationSubring_iff _ _).mpr (valuation_lt_one_preserved_valuation_transcendence_basis_3 x hx).le
  have ev : ∀ (X : Fin 3 → PadicAlgCl p)
      (P : MvPolynomial (Fin 3) (NormedField.valuation (K := PadicAlgCl p)).valuationSubring),
      MvPolynomial.eval X (MvPolynomial.map
      (algebraMap (NormedField.valuation (K := PadicAlgCl p)).valuationSubring (PadicAlgCl p)) P) =
      MvPolynomial.aeval X P := fun X P => by rw [MvPolynomial.eval_map, MvPolynomial.aeval_def]
  rw [ev] at h h'
  rw [MvPolynomial.pderiv_map, ev] at hq
  let Z : Fin 3 → (NormedField.valuation (K := PadicAlgCl p)).valuationSubring :=
    ![⟨a, mem a ha⟩, ⟨b, mem b hb⟩, ⟨t', mem t' ht'⟩]
  have morphism_evaluation_at_points : (fun i => algebraMap _ (PadicAlgCl p) (Z i)) = ![a, b, t'] := by
    funext i; fin_cases i <;> rfl
  have h_char_eval : ∀ i, algebraMap _ (PadicAlgCl p) (Z i) = ![a, b, t'] i := fun i => congrFun morphism_evaluation_at_points i
  have hX : ∀ i, NormedField.valuation (![a, b, t] i) ≤ 1 := by
    intro i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] <;> exact (valuation_lt_one_preserved_valuation_transcendence_basis_3 _ (by assumption)).le
  have hY : ∀ i, NormedField.valuation (![a, b, t'] i) ≤ 1 := by
    intro i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] <;> exact (valuation_lt_one_preserved_valuation_transcendence_basis_3 _ (by assumption)).le
  have h3 := three_var_aeval_derivative_approximation NormedField.valuation hR ![a, b, t] ![a, b, t'] Z hX hY
    (by intro i hi; fin_cases i <;> first | rfl | exact absurd rfl hi)
    (NormedField.valuation (t - t'))
    (by intro i; rw [h_char_eval]; fin_cases i <;> simp)
    (by intro i; rw [h_char_eval]; fin_cases i <;> simp) Ψ
  rw [← aeval_algebraMap_eq_eval, morphism_evaluation_at_points] at h3
  change NormedField.valuation (MvPolynomial.aeval ![a, b, t] Ψ - MvPolynomial.aeval ![a, b, t'] Ψ -
    (t - t') * MvPolynomial.aeval ![a, b, t'] (MvPolynomial.pderiv 2 Ψ)) ≤
    NormedField.valuation (t - t') * NormedField.valuation (t - t') at h3
  rw [← h, ← h'] at h3
  have e : t - t' - (t - t') * MvPolynomial.aeval ![a, b, t'] (MvPolynomial.pderiv 2 Ψ) =
      (t - t') * (1 - MvPolynomial.aeval ![a, b, t'] (MvPolynomial.pderiv 2 Ψ)) := by ring
  rw [e, map_mul, Valuation.map_one_sub_of_lt _ hq, mul_one] at h3
  by_contra kernel_nonzero_3
  have hpos : 0 < NormedField.valuation (t - t') :=
    (Valuation.pos_iff _).mpr (sub_ne_zero.mpr kernel_nonzero_3)
  have hlt : NormedField.valuation (t - t') < 1 := by
    have : t - t' = t + (-t') := sub_eq_add_neg t t'
    rw [this]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _)
      (max_lt (valuation_lt_one_preserved_valuation_transcendence_basis_3 t ht) (by rw [Valuation.map_neg]; exact valuation_lt_one_preserved_valuation_transcendence_basis_3 t' ht'))
  exact absurd h3 (not_le.mpr (mul_lt_of_lt_one_right hpos hlt))

theorem valuation_of_polynomial_eval_at_root {K F Γ₀ : Type*} [Field K] [Field F] [Algebra K F]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
    (hK : ∀ s : K, v (algebraMap K F s) ≤ 1) (hK1 : ∀ s : K, s ≠ 0 → v (algebraMap K F s) = 1)
    (z : F) (a : K) (hε : v (z - algebraMap K F a) < 1) (P : K[X]) (hP : P ≠ 0) :
    v (aeval z P) = v (z - algebraMap K F a) ^ P.rootMultiplicity a := by
  obtain ⟨Q, hQ, hdvd⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP a
  have hQa : Q.eval a ≠ 0 := fun h => hdvd (Polynomial.dvd_iff_isRoot.mpr h)
  have hz : v z ≤ 1 := by
    have : z = (z - algebraMap K F a) + algebraMap K F a := by ring
    rw [this]; exact (v.map_add _ _).trans (max_le hε.le (hK a))
  have hl := (univ_poly_aeval_valuation_bound v hK z (algebraMap K F a) hz (hK a) Q).2.2
  rw [Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval] at hl
  have h_q_exists_4 : v (aeval z Q) = 1 := by
    rw [← hK1 _ hQa]
    exact v.map_eq_of_sub_lt (hl.trans_lt (hε.trans_le (hK1 _ hQa).ge))
  conv_lhs => rw [hQ]
  rw [map_mul, map_pow, map_sub, aeval_X, aeval_C, map_mul, map_pow, h_q_exists_4, mul_one]

theorem valuation_ring_bounded_iff {K F Γ₀ : Type*} [Field K] [Field F] [Algebra K F]
    [LinearOrderedCommGroupWithZero Γ₀] (u u' : Valuation F Γ₀)
    (hK : ∀ s : K, u (algebraMap K F s) ≤ 1) (hK1 : ∀ s : K, s ≠ 0 → u (algebraMap K F s) = 1)
    (hK' : ∀ s : K, u' (algebraMap K F s) ≤ 1)
    (h_poly_bound_2 : ∀ s : K, s ≠ 0 → u' (algebraMap K F s) = 1)
    (z : F) (a : K) (hπ : z - algebraMap K F a ≠ 0) (hε : u (z - algebraMap K F a) < 1)
    (hε' : u' (z - algebraMap K F a) < 1) (B : F) (hB : B ∈ K⟮z⟯) : u B ≤ 1 ↔ u' B ≤ 1 := by
  obtain ⟨P, Q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff K B).mp hB
  by_cases hP : P = 0
  · simp [hP]
  by_cases hQ : Q = 0
  · simp [hQ]
  have key : ∀ w : Valuation F Γ₀, (∀ s : K, w (algebraMap K F s) ≤ 1) →
      (∀ s : K, s ≠ 0 → w (algebraMap K F s) = 1) → w (z - algebraMap K F a) < 1 →
      (w (aeval z P / aeval z Q) ≤ 1 ↔ Q.rootMultiplicity a ≤ P.rootMultiplicity a) := by
    intro w h1 h2 h3
    have h0 : 0 < w (z - algebraMap K F a) := (Valuation.pos_iff w).mpr hπ
    rw [map_div₀, valuation_of_polynomial_eval_at_root w h1 h2 z a h3 P hP, valuation_of_polynomial_eval_at_root w h1 h2 z a h3 Q hQ,
      div_le_one₀ (pow_pos h0 _), pow_le_pow_iff_right_of_lt_one₀ h0 h3]
  rw [key u hK hK1 hε, key u' hK' h_poly_bound_2 hε']

theorem mvpolynomial_aeval_in_intermediate_field {K F : Type*} [Field K] [Field F] [Algebra K F] (S : IntermediateField K F)
    (X : Fin 3 → F) (hX : ∀ i, X i ∈ S) (P : MvPolynomial (Fin 3) K) :
    MvPolynomial.aeval X P ∈ S := by
  induction P using MvPolynomial.induction_on with
  | C s => rw [MvPolynomial.aeval_C]; exact S.algebraMap_mem s
  | add P Q hP hQ => rw [map_add]; exact add_mem hP hQ
  | mul_X P i hP => rw [map_mul, MvPolynomial.aeval_X]; exact mul_mem hP (hX i)

theorem approximation_in_adjoin_two_elements {K F Γ₀ : Type*} [Field K] [Field F] [Algebra K F]
    [LinearOrderedCommGroupWithZero Γ₀] (u u' : Valuation F Γ₀)
    (hK : ∀ s : K, u (algebraMap K F s) ≤ 1) (hK' : ∀ s : K, u' (algebraMap K F s) ≤ 1)
    (z η : F) (ε ε' : Γ₀) (hε : ε ≤ 1) (hε' : ε' ≤ 1) (hz : u z ≤ 1) (hz' : u' z ≤ 1)
    (hη : u η ≤ 1) (eta_bound : u' η ≤ 1)
    (hx : ∀ N : ℕ, ∃ y ∈ K⟮z⟯, u (η - y) ≤ ε ^ N ∧ u' (η - y) ≤ ε' ^ N)
    (A : F) (hA : A ∈ Algebra.adjoin K {z, η}) :
    u A ≤ 1 ∧ u' A ≤ 1 ∧ ∀ N : ℕ, ∃ B ∈ K⟮z⟯, u (A - B) ≤ ε ^ N ∧ u' (A - B) ≤ ε' ^ N := by
  induction hA using Algebra.adjoin_induction with
  | mem x hx0 =>
    rcases Set.mem_insert_iff.mp hx0 with rfl | hx0
    · exact ⟨hz, hz', fun N => ⟨x, IntermediateField.mem_adjoin_simple_self K x, by simp, by simp⟩⟩
    · rw [Set.mem_singleton_iff] at hx0
      subst hx0
      exact ⟨hη, eta_bound, hx⟩
  | algebraMap s =>
    exact ⟨hK s, hK' s, fun N => ⟨_, IntermediateField.algebraMap_mem _ s, by simp, by simp⟩⟩
  | add x y _ _ hx hy =>
    refine ⟨(u.map_add _ _).trans (max_le hx.1 hy.1), (u'.map_add _ _).trans (max_le hx.2.1 hy.2.1),
      fun N => ?_⟩
    obtain ⟨B, hB, h1, h2⟩ := hx.2.2 N
    obtain ⟨C, hC, h3, h4⟩ := hy.2.2 N
    refine ⟨B + C, add_mem hB hC, ?_, ?_⟩ <;> rw [add_sub_add_comm]
    · exact (u.map_add _ _).trans (max_le h1 h3)
    · exact (u'.map_add _ _).trans (max_le h2 h4)
  | mul x y _ _ hx hy =>
    refine ⟨?_, ?_, fun N => ?_⟩
    · rw [map_mul]; exact (mul_le_mul' hx.1 hy.1).trans (by rw [mul_one])
    · rw [map_mul]; exact (mul_le_mul' hx.2.1 hy.2.1).trans (by rw [mul_one])
    obtain ⟨B, hB, h1, h2⟩ := hx.2.2 N
    obtain ⟨C, hC, h3, h4⟩ := hy.2.2 N
    have e : x * y - B * C = (x - B) * y + B * (y - C) := by ring
    have hB1 : u B ≤ 1 := by
      have : B = x - (x - B) := by ring
      rw [this]; exact (u.map_sub _ _).trans (max_le hx.1 (h1.trans (pow_le_one₀ zero_le' hε)))
    have h_lift_seq_eq_limit : u' B ≤ 1 := by
      have : B = x - (x - B) := by ring
      rw [this]; exact (u'.map_sub _ _).trans (max_le hx.2.1 (h2.trans (pow_le_one₀ zero_le' hε')))
    refine ⟨B * C, mul_mem hB hC, ?_, ?_⟩ <;> rw [e]
    · refine (u.map_add _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
      · exact (mul_le_mul' h1 hy.1).trans (by rw [mul_one])
      · exact (mul_le_mul' hB1 h3).trans (by rw [one_mul])
    · refine (u'.map_add _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
      · exact (mul_le_mul' h2 hy.2.1).trans (by rw [mul_one])
      · exact (mul_le_mul' h_lift_seq_eq_limit h4).trans (by rw [one_mul])

theorem padic_algcl_valuation_trivial_on_nonzero {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {v : Valuation F Γ} (boolean_component_weight : theory_with_continuous_lub (PadicAlgCl p) v) :
    (∀ s : PadicAlgCl p, v (algebraMap _ F s) ≤ 1) ∧
      ∀ s : PadicAlgCl p, s ≠ 0 → v (algebraMap _ F s) = 1 := by
  have h1 : ∀ s : PadicAlgCl p, s ≠ 0 → v (algebraMap _ F s) = 1 := fun s hs =>
    unit_with_zero_val_and_offset_eq_one ((Valuation.ne_zero_iff v).mpr ((_root_.map_ne_zero _).mpr hs)) (boolean_component_weight.1 _)
      (boolean_component_weight.2 s)
  refine ⟨fun s => ?_, h1⟩
  by_cases hs : s = 0
  · simp [hs]
  · exact (h1 s hs).le

theorem padic_valuation_ratio_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c a : PadicAlgCl p} (ha : stabilized_up_to_n c a) {v : Valuation F Γ}
    (hK : ∀ s : PadicAlgCl p, v (algebraMap _ F s) ≤ 1)
    (hK1 : ∀ s : PadicAlgCl p, s ≠ 0 → v (algebraMap _ F s) = 1)
    (hε : v (z - algebraMap _ F a) < 1) :
    v z ≤ 1 ∧ v (algebraMap _ F c / z) ≤ 1 ∧
      v (algebraMap _ F c / z - algebraMap _ F (c / a)) ≤ v (z - algebraMap _ F a) := by
  have hz : v z ≤ 1 := by
    have : z = (z - algebraMap _ F a) + algebraMap _ F a := by ring
    rw [this]; exact (v.map_add _ _).trans (max_le hε.le (hK a))
  by_cases hc : c = 0
  · simp [hc, hz]
  have ha0 : a ≠ 0 := by
    rintro rfl
    rcases ha.2 with h | h
    · exact hc h
    · simp at h; exact absurd h (not_lt.mpr (norm_nonneg c))
  have imaginary_part_inequality := hK1 a ha0
  have coordinate_satisfies_H : v z = 1 := by
    have : z = algebraMap _ F a + (z - algebraMap _ F a) := by ring
    rw [this, v.map_add_eq_of_lt_left (by rw [imaginary_part_inequality]; exact hε), imaginary_part_inequality]
  have norm_nonneg_z : z ≠ 0 := by intro h; rw [h, map_zero] at coordinate_satisfies_H; exact zero_ne_one coordinate_satisfies_H
  have dual_alg_hom : algebraMap (PadicAlgCl p) F a ≠ 0 := (_root_.map_ne_zero _).mpr ha0
  refine ⟨hz, by rw [map_div₀, hK1 c hc, coordinate_satisfies_H, div_one], ?_⟩
  have e : algebraMap _ F c / z - algebraMap _ F (c / a) =
      algebraMap _ F c * (-(z - algebraMap _ F a)) / (z * algebraMap _ F a) := by
    rw [map_div₀]; field_simp; ring
  rw [e, map_div₀, map_mul, map_mul, Valuation.map_neg, hK1 c hc, coordinate_satisfies_H, imaginary_part_inequality]
  simp

theorem padic_eta_evaluation_formula {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : minimal_polynomial_condition_valuation_derivation_framework z c η Φ) {a : PadicAlgCl p} (ha : stabilized_up_to_n c a) {v : Valuation F Γ}
    (hK : ∀ s : PadicAlgCl p, v (algebraMap _ F s) ≤ 1)
    (hK1 : ∀ s : PadicAlgCl p, s ≠ 0 → v (algebraMap _ F s) = 1)
    (hε : v (z - algebraMap _ F a) < 1) {s : PadicAlgCl p} (hs : v (η - algebraMap _ F s) < 1) :
    v η ≤ 1 ∧ s = MvPolynomial.eval ![a, c / a, s] Φ := by
  obtain ⟨hz, hw, hwb⟩ := padic_valuation_ratio_bound ha hK hK1 hε
  have hη : v η ≤ 1 := by
    have : η = (η - algebraMap _ F s) + algebraMap _ F s := by ring
    rw [this]; exact (v.map_add _ _).trans (max_le hs.le (hK s))
  refine ⟨hη, ?_⟩
  have hm : max (v (z - algebraMap _ F a)) (v (η - algebraMap _ F s)) < 1 := max_lt hε hs
  have hl := (mvpol_aeval_valuation_bound v hK ![z, algebraMap _ F c / z, η]
    (fun i => algebraMap _ F (![a, c / a, s] i))
    (by intro i; fin_cases i; exacts [hz, hw, hη]) (fun i => hK _)
    (max (v (z - algebraMap _ F a)) (v (η - algebraMap _ F s)))
    (by
      intro i; fin_cases i
      exacts [le_max_left _ _, hwb.trans (le_max_left _ _), le_max_right _ _])
    Φ).2.2
  rw [aeval_algebraMap_eq_eval, ← hE.root] at hl
  by_contra kernel_nonzero_3
  have h1 := hK1 _ (sub_ne_zero.mpr kernel_nonzero_3)
  have e : algebraMap (PadicAlgCl p) F (s - MvPolynomial.eval ![a, c / a, s] Φ) =
      -(η - algebraMap _ F s) + (η - algebraMap _ F (MvPolynomial.eval ![a, c / a, s] Φ)) := by
    rw [map_sub]; ring
  rw [e] at h1
  have := (v.map_add _ _).trans (max_le (by rw [v.map_neg]; exact le_max_right _ _) hl)
  rw [h1] at this
  exact absurd (this.trans_lt hm) (lt_irrefl 1)

theorem valuation_quotient_bounded_iff {F Γ₀ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation F Γ₀) {A Q B C : F} (hQ : Q ≠ 0) (h1 : v (A - B) < v Q) (h2 : v (Q - C) < v Q) :
    v (A / Q) ≤ 1 ↔ v (B / C) ≤ 1 := by
  have hC : v C = v Q := v.map_eq_of_sub_lt (by rw [v.map_sub_swap]; exact h2)
  have hpos : 0 < v Q := (Valuation.pos_iff v).mpr hQ
  rw [map_div₀, map_div₀, div_le_one₀ hpos, hC, div_le_one₀ hpos]
  constructor
  · intro h
    have : B = A - (A - B) := by ring
    rw [this]; exact (v.map_sub _ _).trans (max_le h h1.le)
  · intro h
    have : A = B + (A - B) := by ring
    rw [this]; exact (v.map_add _ _).trans (max_le h h1.le)

theorem padic_valuation_agreement_on_all {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : minimal_polynomial_condition_valuation_derivation_framework z c η Φ) {a : PadicAlgCl p} (ha : stabilized_up_to_n c a) {u u' : Valuation F Γ}
    (hu : theory_with_continuous_lub (PadicAlgCl p) u) (h1 : u (z - algebraMap _ F a) < 1) {t : PadicAlgCl p} (ht : ‖t‖ < 1)
    (h2 : u (η - algebraMap _ F t) < 1) (hu' : residue_conditions z η a u') : ∀ g, u g ≤ 1 ↔ u' g ≤ 1 := by
  obtain ⟨hK, hK1⟩ := padic_algcl_valuation_trivial_on_nonzero hu
  obtain ⟨hK', h_poly_bound_2⟩ := padic_algcl_valuation_trivial_on_nonzero hu'.1
  have hε' : u' (z - algebraMap _ F a) < 1 := unit_with_zero_val_and_one_offset_lt_one (hu'.1.1 _) hu'.2.1
  obtain ⟨t', h_mem_t_prime, hu'_snd_snd⟩ := hu'.2.2
  have hπ : z - algebraMap _ F a ≠ 0 := by
    intro h
    exact hE.free (by rw [sub_eq_zero.mp h]; exact isAlgebraic_algebraMap a)
  obtain ⟨hz, hw, hwb⟩ := padic_valuation_ratio_bound ha hK hK1 h1
  obtain ⟨hz', hw', h_mul_aeval_eq_one⟩ := padic_valuation_ratio_bound ha hK' h_poly_bound_2 hε'
  obtain ⟨hη, alg_closed_sqrt⟩ := padic_eta_evaluation_formula hE ha hK hK1 h1 h2
  obtain ⟨eta_bound, norm_of_matrix_mul_vec⟩ := padic_eta_evaluation_formula hE ha hK' h_poly_bound_2 hε' hu'_snd_snd
  have hb : ‖c / a‖ < 1 := by
    rcases ha.2 with h | h
    · simp [h]
    · have hpos : 0 < ‖a‖ := lt_of_le_of_lt (norm_nonneg c) h
      rw [norm_div, div_lt_one hpos]; exact h
  have h_norm_sq_nonneg : t = t' := fixed_point_uniqueness_small_norm Φ hE.int hE.one ha.1 hb ht h_mem_t_prime alg_closed_sqrt norm_of_matrix_mul_vec
  subst h_norm_sq_nonneg
  have hd : 1 - MvPolynomial.eval ![a, c / a, t] (MvPolynomial.pderiv 2 Φ) ≠ 0 := by
    intro h
    have := pderiv_eval_norm_lt_one Φ hE.int hE.one ha.1 hb ht
    rw [← sub_eq_zero.mp h, norm_one] at this
    exact lt_irrefl 1 this
  obtain ⟨x, hx0, hxs⟩ : ∃ x : ℕ → F, x 0 = algebraMap _ F t ∧ ∀ k, x (k + 1) =
      x k - (x k - MvPolynomial.aeval ![z, algebraMap _ F c / z, x k] Φ) /
        algebraMap _ F (1 - MvPolynomial.eval ![a, c / a, t] (MvPolynomial.pderiv 2 Φ)) :=
    ⟨fun n => Nat.rec (algebraMap _ F t) (fun _ y => y - (y - MvPolynomial.aeval
      ![z, algebraMap _ F c / z, y] Φ) / algebraMap _ F
        (1 - MvPolynomial.eval ![a, c / a, t] (MvPolynomial.pderiv 2 Φ))) n, rfl, fun _ => rfl⟩
  have hN := hensel_lemma_iteration_convergence u hK hK1 Φ z _ η a (c / a) t hz hw hwb h1 hE.root alg_closed_sqrt hd h2 x hx0 hxs
  have hN' := hensel_lemma_iteration_convergence u' hK' h_poly_bound_2 Φ z _ η a (c / a) t hz' hw' h_mul_aeval_eq_one hε' hE.root alg_closed_sqrt hd
    hu'_snd_snd x hx0 hxs
  have hxm : ∀ k, x k ∈ (PadicAlgCl p)⟮z⟯ := by
    intro k
    induction k with
    | zero => rw [hx0]; exact IntermediateField.algebraMap_mem _ t
    | succ k ih =>
      rw [hxs k]
      refine sub_mem ih (div_mem (sub_mem ih (mvpolynomial_aeval_in_intermediate_field _ _ ?_ Φ))
        (IntermediateField.algebraMap_mem _ _))
      intro i
      fin_cases i
      · exact IntermediateField.mem_adjoin_simple_self _ z
      · exact div_mem (IntermediateField.algebraMap_mem _ c)
          (IntermediateField.mem_adjoin_simple_self _ z)
      · exact ih
  have hx : ∀ N : ℕ, ∃ y ∈ (PadicAlgCl p)⟮z⟯, u (η - y) ≤ u (z - algebraMap _ F a) ^ N ∧
      u' (η - y) ≤ u' (z - algebraMap _ F a) ^ N := by
    intro N
    refine ⟨x N, hxm N, (hN N).trans ?_, (hN' N).trans ?_⟩
    · rw [pow_succ]; exact (mul_le_mul' le_rfl h1.le).trans (by rw [mul_one])
    · rw [pow_succ]; exact (mul_le_mul' le_rfl hε'.le).trans (by rw [mul_one])
  intro g
  have hg : g ∈ (PadicAlgCl p)⟮z, η⟯ := by rw [hE.gen]; exact IntermediateField.mem_top
  obtain ⟨A, hA, Q, hQ, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hg
  by_cases h_log_height_nonneg_2 : Q = 0
  · simp [h_log_height_nonneg_2]
  have h_approximation := approximation_in_adjoin_two_elements u u' hK hK' z η _ _ h1.le hε'.le hz hz' hη eta_bound hx A hA
  have adjoin_approx := approximation_in_adjoin_two_elements u u' hK hK' z η _ _ h1.le hε'.le hz hz' hη eta_bound hx Q hQ
  obtain ⟨height_bound_implications, hN1⟩ := zero_val_lt_one_archimedean (hu.1 _) (hu.1 Q) ((Valuation.ne_zero_iff u).mpr h_log_height_nonneg_2) h1
  obtain ⟨N2, hN2⟩ :=
    zero_val_lt_one_archimedean (hu'.1.1 _) (hu'.1.1 Q) ((Valuation.ne_zero_iff u').mpr h_log_height_nonneg_2) hε'
  have hM1 : u (z - algebraMap _ F a) ^ (height_bound_implications + N2) < u Q :=
    lt_of_le_of_lt (pow_le_pow_of_le_one zero_le' h1.le (Nat.le_add_right _ _)) hN1
  have hM2 : u' (z - algebraMap _ F a) ^ (height_bound_implications + N2) < u' Q :=
    lt_of_le_of_lt (pow_le_pow_of_le_one zero_le' hε'.le (Nat.le_add_left _ _)) hN2
  obtain ⟨integral_element_in_integral_closure_valuation_integral_closure, hBA, a1, a2⟩ := h_approximation.2.2 (height_bound_implications + N2)
  obtain ⟨local_basis, h_common_denom_2, q_bracket_bound, pm_identity⟩ := adjoin_approx.2.2 (height_bound_implications + N2)
  rw [valuation_quotient_bounded_iff u h_log_height_nonneg_2 (a1.trans_lt hM1) (q_bracket_bound.trans_lt hM1),
    valuation_quotient_bounded_iff u' h_log_height_nonneg_2 (a2.trans_lt hM2) (pm_identity.trans_lt hM2)]
  exact valuation_ring_bounded_iff u u' hK hK1 hK' h_poly_bound_2 z a hπ h1 hε' _ (div_mem hBA h_common_denom_2)

theorem gamma_decomposition_formula_valuation_uniqueness_convergence_2 (γ : Γ) (h : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (log_cubed_bound γ, -valuation_int_part γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp [log_cubed_bound, valuation_int_part]

theorem one_eq_zero_valuation_uniqueness_convergence : valuation_int_part (1 : Γ) = 0 := by
  simp [valuation_int_part]
  rfl

theorem gamma_eq_one_if_components_zero (γ : Γ) (h : γ ≠ 0) (h1 : log_cubed_bound γ = 0) (h2 : valuation_int_part γ = 0) : γ = 1 := by
  rw [gamma_decomposition_formula_valuation_uniqueness_convergence_2 γ h, h1, h2]
  rfl

theorem gamma_lt_one_if_second_component_positive (γ : Γ) (h1 : log_cubed_bound γ = 0) (h2 : 0 < valuation_int_part γ) : γ < 1 := by
  have h : γ ≠ 0 := by
    rintro rfl
    simp [valuation_int_part] at h2
  rw [gamma_decomposition_formula_valuation_uniqueness_convergence_2 γ h, h1, ← WithZero.coe_one, WithZero.coe_lt_coe]
  show toLex ((0 : ℝ), -valuation_int_part γ) < toLex ((0 : ℝ), (0 : ℤ))
  exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, by omega⟩)

theorem gamma_mul_lt_one_right {a b : Γ} (ha : a ≤ 1) (hb : b < 1) : a * b < 1 :=
  lt_of_le_of_lt (mul_le_of_le_one_left' ha) hb

theorem gamma_mul_lt_one_left {a b : Γ} (ha : a < 1) (hb : b ≤ 1) : a * b < 1 :=
  lt_of_le_of_lt (mul_le_of_le_one_right' hb) ha

theorem padic_algcl_nonzero_valuation_eq_one {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {u : Valuation F Γ} (hu : theory_with_continuous_lub (PadicAlgCl p) u)
    {t : PadicAlgCl p} (ht : t ≠ 0) : u (algebraMap _ F t) = 1 :=
  gamma_eq_one_if_components_zero _ ((Valuation.ne_zero_iff u).2 ((_root_.map_ne_zero _).2 ht)) (hu.1 _) (hu.2 t)

theorem valuation_bounded_on_algebra_map_valuation_uniqueness_convergence {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {u : Valuation F Γ} (hu : theory_with_continuous_lub (PadicAlgCl p) u)
    (t : PadicAlgCl p) : u (algebraMap _ F t) ≤ 1 := by
  by_cases ht : t = 0
  · simp [ht]
  · exact (padic_algcl_nonzero_valuation_eq_one hu ht).le

theorem valuation_bounded_near_integral_element {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {u : Valuation F Γ} (hu : theory_with_continuous_lub (PadicAlgCl p) u) {x : F}
    {x0 : PadicAlgCl p} (h : u (x - algebraMap _ F x0) < 1) : u x ≤ 1 := by
  have := Valuation.map_add u (x - algebraMap _ F x0) (algebraMap _ F x0)
  rw [sub_add_cancel] at this
  exact this.trans (max_le h.le (valuation_bounded_on_algebra_map_valuation_uniqueness_convergence hu x0))

theorem valuation_product_close_to_integral {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {u : Valuation F Γ} (hu : theory_with_continuous_lub (PadicAlgCl p) u) {x y : F}
    {x0 residual_vector : PadicAlgCl p} (hx : u (x - algebraMap _ F x0) < 1)
    (hy : u (y - algebraMap _ F residual_vector) < 1) : u (x * y - algebraMap _ F (x0 * residual_vector)) < 1 := by
  have e : x * y - algebraMap _ F (x0 * residual_vector) =
      x * (y - algebraMap _ F residual_vector) + (x - algebraMap _ F x0) * algebraMap _ F residual_vector := by
    rw [map_mul]
    ring
  rw [e]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
  · rw [map_mul]
    exact gamma_mul_lt_one_right (valuation_bounded_near_integral_element hu hx) hy
  · rw [map_mul]
    exact gamma_mul_lt_one_left hx (valuation_bounded_on_algebra_map_valuation_uniqueness_convergence hu residual_vector)

theorem valuation_power_close_to_integral {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {u : Valuation F Γ} (hu : theory_with_continuous_lub (PadicAlgCl p) u) {x : F}
    {x0 : PadicAlgCl p} (hx : u (x - algebraMap _ F x0) < 1) (n : ℕ) :
    u (x ^ n - algebraMap _ F (x0 ^ n)) < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact valuation_product_close_to_integral hu ih hx

theorem norm_sum_of_small_terms {p : ℕ} [Fact p.Prime] {α : Type} (s : Finset α)
    (f : α → PadicAlgCl p) (h : ∀ i ∈ s, ‖f i‖ < 1) : ‖∑ i ∈ s, f i‖ < 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt
      (h _ (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem valuation_bounded_on_adjoin_valuation_uniqueness_convergence {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {a : PadicAlgCl p} {u : Valuation F Γ}
    (hu : residue_conditions z η a u) : ∀ x ∈ Algebra.adjoin (PadicAlgCl p) {z, η}, u x ≤ 1 := by
  have hz : u z ≤ 1 := valuation_bounded_near_integral_element hu.1 (gamma_lt_one_if_second_component_positive _ (hu.1.1 _) (by rw [hu.2.1]; norm_num))
  obtain ⟨t, -, ht⟩ := hu.2.2
  have hη : u η ≤ 1 := valuation_bounded_near_integral_element hu.1 ht
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact hz
    · exact hη
  | algebraMap r => exact valuation_bounded_on_algebra_map_valuation_uniqueness_convergence hu.1 r
  | add x y _ _ hx hy => exact (Valuation.map_add _ _ _).trans (max_le hx hy)
  | mul x y _ _ hx hy =>
    rw [map_mul]
    exact mul_le_one' hx hy

theorem valuation_bound_via_polynomial_cancellation {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {a : PadicAlgCl p} {u : Valuation F Γ}
    (hu : residue_conditions z η a u) (q : (PadicAlgCl p)[X]) (hq : q.eval a ≠ 0) (h : F)
    (hh : u (aeval z q * h) ≤ 1) : u h ≤ 1 := by
  obtain ⟨s, hs⟩ := X_sub_C_dvd_sub_C_eval (a := a) (p := q)
  have h1 : aeval z q - algebraMap _ F (q.eval a) = (z - algebraMap _ F a) * aeval z s := by
    have := congrArg (aeval z) hs
    simpa [map_sub, map_mul] using this
  have h_coord : z ∈ Algebra.adjoin (PadicAlgCl p) {z, η} :=
    Algebra.subset_adjoin (Set.mem_insert _ _)
  have h2 : u (aeval z s) ≤ 1 := by
    refine valuation_bounded_on_adjoin_valuation_uniqueness_convergence hu _ ?_
    exact Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
      (aeval_mem_adjoin_singleton _ z)
  have h3 : u (aeval z q) = 1 := by
    have h4 : u (aeval z q - algebraMap _ F (q.eval a)) < u (algebraMap _ F (q.eval a)) := by
      rw [h1, padic_algcl_nonzero_valuation_eq_one hu.1 hq, map_mul]
      exact gamma_mul_lt_one_left
        (gamma_lt_one_if_second_component_positive _ (hu.1.1 _) (by rw [hu.2.1]; norm_num)) h2
    rw [Valuation.map_eq_of_sub_lt _ h4, padic_algcl_nonzero_valuation_eq_one hu.1 hq]
  rwa [map_mul, h3, one_mul] at hh

theorem integral_element_polynomial_clearing {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} (hint : IsIntegral (PadicAlgCl p)⟮z⟯ η)
    (hgen : (PadicAlgCl p)⟮z, η⟯ = ⊤) (h : F) : ∃ q : (PadicAlgCl p)[X], q ≠ 0 ∧
      aeval z q * h ∈ Algebra.adjoin (PadicAlgCl p) {z, η} := by
  let R := Algebra.adjoin (PadicAlgCl p) {z, η}
  have h_eta_in_span : η ∈ R := Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)
  have every_mv_polynomial_is_bounded : ∀ q : (PadicAlgCl p)[X], aeval z q ∈ R := fun q =>
    Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
      (aeval_mem_adjoin_singleton _ z)
  let S : Subalgebra (PadicAlgCl p)⟮z⟯ F :=
    { carrier := {h | ∃ q : (PadicAlgCl p)[X], q ≠ 0 ∧ aeval z q * h ∈ R}
      mul_mem' := by
        rintro x y ⟨q_bracket_bound, h1, hx⟩ ⟨pm_identity, h2, hy⟩
        refine ⟨q_bracket_bound * pm_identity, mul_ne_zero h1 h2, ?_⟩
        rw [map_mul]
        convert R.mul_mem hx hy using 1
        ring
      add_mem' := by
        rintro x y ⟨q_bracket_bound, h1, hx⟩ ⟨pm_identity, h2, hy⟩
        refine ⟨q_bracket_bound * pm_identity, mul_ne_zero h1 h2, ?_⟩
        have := R.add_mem (R.mul_mem (every_mv_polynomial_is_bounded pm_identity) hx) (R.mul_mem (every_mv_polynomial_is_bounded q_bracket_bound) hy)
        rw [map_mul]
        convert this using 1
        ring
      algebraMap_mem' := by
        intro r
        obtain ⟨P, Q, hr⟩ := (mem_adjoin_simple_iff (PadicAlgCl p) (r : F)).1 r.2
        by_cases hQ : aeval z Q = 0
        · refine ⟨1, one_ne_zero, ?_⟩
          have : algebraMap (PadicAlgCl p)⟮z⟯ F r = 0 := by
            rw [IntermediateField.algebraMap_apply, hr, hQ, div_zero]
          rw [this, mul_zero]
          exact R.zero_mem
        · refine ⟨Q, fun h0 => hQ (by rw [h0, map_zero]), ?_⟩
          rw [IntermediateField.algebraMap_apply, hr, mul_div_cancel₀ _ hQ]
          exact every_mv_polynomial_is_bounded P }
  have hS : Algebra.adjoin (PadicAlgCl p)⟮z⟯ {η} ≤ S :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 ⟨1, one_ne_zero, by simpa using h_eta_in_span⟩)
  have htop : (PadicAlgCl p)⟮z⟯⟮η⟯ = ⊤ := by
    rw [← restrictScalars_eq_top_iff (K := PadicAlgCl p), adjoin_simple_adjoin_simple, hgen]
  have hmem : h ∈ (PadicAlgCl p)⟮z⟯⟮η⟯ := by
    rw [htop]
    trivial
  rw [← IntermediateField.mem_toSubalgebra,
    adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic] at hmem
  exact hS hmem

theorem coeff_one_of_substituted_polynomial {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (z w : F) (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    (X - MvPolynomial.aeval ![C z, C w, X] Φ : F[X]).coeff 1 = 1 - ∑ d ∈ Φ.support,
      if 1 = d 2 then algebraMap _ F (Φ.coeff d) * z ^ d 0 * w ^ d 1 else 0 := by
  rw [coeff_sub, coeff_X_one, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', finsetSum_coeff]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Polynomial.algebraMap_apply]
  rw [← C_pow, ← C_pow, ← C_mul, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow]
  simp only [mul_assoc]

theorem integrality_from_valuation_condition {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : minimal_polynomial_condition_valuation_derivation_framework z c η Φ) {a : PadicAlgCl p}
    {u : Valuation F Γ} (hu : residue_conditions z η a u) (ha : a ≠ 0) (imaginary_part_inequality : ‖a‖ < 1)
    (hc : ‖c‖ < ‖a‖) : IsIntegral (PadicAlgCl p)⟮z⟯ η := by
  have hza : u (z - algebraMap _ F a) < 1 :=
    gamma_lt_one_if_second_component_positive _ (hu.1.1 _) (by rw [hu.2.1]; norm_num)
  have coordinate_satisfies_H : u z = 1 := by
    have h4 : u (z - algebraMap _ F a) < u (algebraMap _ F a) := by
      rwa [padic_algcl_nonzero_valuation_eq_one hu.1 ha]
    rw [Valuation.map_eq_of_sub_lt _ h4, padic_algcl_nonzero_valuation_eq_one hu.1 ha]
  have norm_nonneg_z : z ≠ 0 := by
    rintro rfl
    simp at coordinate_satisfies_H
  have ha0 : algebraMap _ F a ≠ 0 := (_root_.map_ne_zero _).2 ha
  have hw : u (algebraMap _ F c / z - algebraMap _ F (c / a)) < 1 := by
    have e : algebraMap _ F c / z - algebraMap _ F (c / a) =
        algebraMap _ F c * (algebraMap _ F a - z) * (z * algebraMap _ F a)⁻¹ := by
      rw [map_div₀]
      field_simp
    rw [e, map_mul, map_mul, map_inv₀, map_mul, coordinate_satisfies_H, padic_algcl_nonzero_valuation_eq_one hu.1 ha, one_mul,
      inv_one, mul_one, Valuation.map_sub_swap]
    exact gamma_mul_lt_one_right (valuation_bounded_on_algebra_map_valuation_uniqueness_convergence hu.1 c) hza
  have hca : ‖c / a‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.2 ha)]
    exact hc
  set e : PadicAlgCl p := ∑ d ∈ Φ.support,
    if 1 = d 2 then Φ.coeff d * a ^ d 0 * (c / a) ^ d 1 else 0 with he
  have hnorm : ‖e‖ < 1 := by
    refine norm_sum_of_small_terms _ _ fun d _ => ?_
    split_ifs with h2
    · rcases Nat.eq_zero_or_pos (d 0) with h0 | h0
      · rcases Nat.eq_zero_or_pos (d 1) with h1 | h1
        · have hd : d = Finsupp.single 2 1 := by
            ext i
            fin_cases i <;> simp [h0, h1, ← h2]
          rw [h0, h1, pow_zero, pow_zero, mul_one, mul_one, hd]
          exact hE.one
        · rw [norm_mul, norm_mul, norm_pow, norm_pow]
          have h5 := hE.int d
          have reduction_coordinate_height_dichotomy : ‖a‖ ^ d 0 ≤ 1 := pow_le_one₀ (norm_nonneg _) imaginary_part_inequality.le
          have h7 : ‖c / a‖ ^ d 1 < 1 := pow_lt_one₀ (norm_nonneg _) hca (by omega)
          calc _ ≤ 1 * 1 * ‖c / a‖ ^ d 1 := by gcongr
            _ < 1 := by simpa using h7
      · rw [norm_mul, norm_mul, norm_pow, norm_pow]
        have h5 := hE.int d
        have reduction_coordinate_height_dichotomy : ‖a‖ ^ d 0 < 1 := pow_lt_one₀ (norm_nonneg _) imaginary_part_inequality (by omega)
        have h7 : ‖c / a‖ ^ d 1 ≤ 1 := pow_le_one₀ (norm_nonneg _) hca.le
        calc _ ≤ 1 * ‖a‖ ^ d 0 * 1 := by gcongr
          _ < 1 := by simpa using reduction_coordinate_height_dichotomy
    · simp
  have h_approx_bound_6 : u ((∑ d ∈ Φ.support, if 1 = d 2 then algebraMap _ F (Φ.coeff d) * z ^ d 0 *
      (algebraMap _ F c / z) ^ d 1 else 0) - algebraMap _ F e) < 1 := by
    rw [he, map_sum, ← Finset.sum_sub_distrib]
    refine Valuation.map_sum_lt u one_ne_zero fun d _ => ?_
    split_ifs
    · refine valuation_product_close_to_integral hu.1 (valuation_product_close_to_integral hu.1 ?_ (valuation_power_close_to_integral hu.1 hza _))
        (valuation_power_close_to_integral hu.1 hw _)
      simp
    · simp
  have kernel_nonzero_3 : (X - MvPolynomial.aeval ![C z, C (algebraMap _ F c / z), X] Φ : F[X]).coeff 1 ≠ 0 := by
    rw [coeff_one_of_substituted_polynomial, sub_ne_zero]
    intro h1
    rw [← h1] at h_approx_bound_6
    have h2 : (1 : PadicAlgCl p) - e ≠ 0 := by
      intro h3
      rw [sub_eq_zero] at h3
      rw [← h3, norm_one] at hnorm
      exact lt_irrefl _ hnorm
    have h3 := padic_algcl_nonzero_valuation_eq_one hu.1 h2
    rw [map_sub, map_one] at h3
    rw [h3] at h_approx_bound_6
    exact lt_irrefl _ h_approx_bound_6
  have hpos : 0 < finrank (PadicAlgCl p)⟮z⟯ F := by
    rw [← hE.least]
    exact Nat.lt_of_lt_of_le one_pos (le_natDegree_of_ne_zero kernel_nonzero_3)
  have := Module.finite_of_finrank_pos hpos
  exact IsIntegral.of_finite _ _

theorem finite_nonvanishing_valuation_set {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : minimal_polynomial_condition_valuation_derivation_framework z c η Φ)
    {u : PadicAlgCl p → Valuation F Γ} (hu : ∀ a, stabilized_up_to_n c a → residue_conditions z η a (u a)) (g : F) (hg : g ≠ 0) :
    {a | stabilized_up_to_n c a ∧ valuation_int_part (u a g) ≠ 0}.Finite := by
  obtain ⟨a0, ha0⟩ := exists_rho_for_small_c hE.thin
  have hc : ‖c‖ < ‖a0‖ := by simpa using ha0.2.2.2
  have hIn : stabilized_up_to_n c a0 := ⟨ha0.2.2.1, Or.inr hc⟩
  have hint := integrality_from_valuation_condition hE (hu a0 hIn) ha0.2.1 ha0.2.2.1 hc
  obtain ⟨q_bracket_bound, integral_valued_implies_bounded_denominator, h1⟩ := integral_element_polynomial_clearing hint hE.gen g
  obtain ⟨pm_identity, norm_inv_two_rat_le_one, h2⟩ := integral_element_polynomial_clearing hint hE.gen g⁻¹
  refine ((Polynomial.finite_setOfPred_isRoot integral_valued_implies_bounded_denominator).union
    (Polynomial.finite_setOfPred_isRoot norm_inv_two_rat_le_one)).subset ?_
  rintro a ⟨ha, kernel_nonzero_3⟩
  by_contra hmem
  simp only [Set.mem_union, Set.mem_ofPred_eq, IsRoot.def, not_or] at hmem
  apply kernel_nonzero_3
  have hg1 := valuation_bound_via_polynomial_cancellation (hu a ha) q_bracket_bound hmem.1 g (valuation_bounded_on_adjoin_valuation_uniqueness_convergence (hu a ha) _ h1)
  have hg2 := valuation_bound_via_polynomial_cancellation (hu a ha) pm_identity hmem.2 g⁻¹ (valuation_bounded_on_adjoin_valuation_uniqueness_convergence (hu a ha) _ h2)
  have h3 : u a g = 1 := by
    refine le_antisymm hg1 ?_
    by_contra h4
    rw [not_le] at h4
    have h5 := gamma_mul_lt_one_left h4 hg2
    rw [← map_mul, mul_inv_cancel₀ hg, map_one] at h5
    exact lt_irrefl _ h5
  rw [h3]
  exact one_eq_zero_valuation_uniqueness_convergence

theorem valuation_lt_one_iff_log_negative {γ : Γ} (h0 : γ ≠ 0) (specialized_chart_implication : valuation_int_part γ = 0) : γ < 1 ↔ log_cubed_bound γ < 0 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hl : log_cubed_bound (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
    simp [log_cubed_bound]
  have ho : valuation_int_part (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
    simp [valuation_int_part]
  rw [ho, neg_eq_zero] at specialized_chart_implication
  rw [hl, WithZero.coe_lt_one, ← Multiplicative.toAdd_lt, toAdd_one, Prod.Lex.lt_iff]
  simp [specialized_chart_implication]

theorem valuation_eq_one_from_vanishing {γ : Γ} (h0 : γ ≠ 0) (hlg : log_cubed_bound γ = 0) (specialized_chart_implication : valuation_int_part γ = 0) : γ = 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hl : log_cubed_bound (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
    simp [log_cubed_bound]
  have ho : valuation_int_part (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
    simp [valuation_int_part]
  rw [hl] at hlg
  rw [ho, neg_eq_zero] at specialized_chart_implication
  have : Multiplicative.toAdd x = 0 := by
    apply ofLex.injective
    exact Prod.ext (by simpa using hlg) (by simpa using specialized_chart_implication)
  rw [← WithZero.coe_one]
  congr 1

theorem valuation_lt_one_from_positive {γ : Γ} (h0 : γ ≠ 0) (hlg : log_cubed_bound γ = 0) (specialized_chart_implication : 0 < valuation_int_part γ) : γ < 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hl : log_cubed_bound (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
    simp [log_cubed_bound]
  have ho : valuation_int_part (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
    simp [valuation_int_part]
  rw [hl] at hlg
  rw [ho] at specialized_chart_implication
  rw [WithZero.coe_lt_one, ← Multiplicative.toAdd_lt, toAdd_one, Prod.Lex.lt_iff]
  right
  exact ⟨by simpa using hlg, by simp; omega⟩

theorem valuation_one_is_zero_valuation_uniqueness_convergence : valuation_int_part (1 : Γ) = 0 := by
  rw [← WithZero.coe_one]
  simp [valuation_int_part]
  rfl

namespace approximation_valuation_bounds_2

def approximation_condition_def {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (z : F) (c : PadicAlgCl p) (v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ) (r1 r2 : ℝ)
    (x : F) : Prop :=
  ∀ ε : PadicAlgCl p, ε ≠ 0 → ∃ L : (PadicAlgCl p)[X], ∃ m : ℕ, (r1 = 0 → m = 0) ∧
    ∀ a ρ, good_sequence_properties c a ρ → r1 ≤ max ‖a‖ ‖ρ‖ → max ‖a‖ ‖ρ‖ ≤ r2 →
      v a ρ (x - aeval z L / z ^ m) ≤ v a ρ (algebraMap _ F ε)

theorem taylor_expansion_three_vars {K : Type} [Field K] (q : Fin 3 → K)
    (P : MvPolynomial (Fin 3) K) : ∃ A : Fin 3 → MvPolynomial (Fin 3) K,
      P - MvPolynomial.C (MvPolynomial.eval q P) =
        ∑ i, (MvPolynomial.X i - MvPolynomial.C (q i)) * A i ∧
      MvPolynomial.eval q (A 2) = MvPolynomial.eval q (MvPolynomial.pderiv 2 P) := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simp, by simp⟩
  | add P Q hP hQ =>
    obtain ⟨A, hA, hA2⟩ := hP
    obtain ⟨B, hB, etale_lifting_3⟩ := hQ
    refine ⟨A + B, ?_, ?_⟩
    · simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, map_add]
      linear_combination hA + hB
    · simp [hA2, etale_lifting_3]
  | mul_X P n hP =>
    obtain ⟨A, hA, hA2⟩ := hP
    refine ⟨fun i => A i * MvPolynomial.X n +
      if i = n then MvPolynomial.C (MvPolynomial.eval q P) else 0, ?_, ?_⟩
    · simp only [Fin.sum_univ_three] at hA ⊢
      fin_cases n <;> simp <;> linear_combination (MvPolynomial.X _) * hA
    · fin_cases n <;> simp [hA2, MvPolynomial.pderiv_X] <;> ring

theorem aeval_bounded_by_valuation {K F : Type} [Field K] [Field F] [Algebra K F] (u : Valuation F Γ)
    (hK : ∀ k : K, u (algebraMap K F k) ≤ 1) (ev : Fin 3 → F) (homogeneous_form_eval_diophantine_approximation_main_2 : ∀ i, u (ev i) ≤ 1)
    (P : MvPolynomial (Fin 3) K) : u (MvPolynomial.aeval ev P) ≤ 1 := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hK a
  | add P Q hP hQ =>
    rw [map_add]
    exact u.map_add_le hP hQ
  | mul_X P n hP =>
    rw [map_mul, MvPolynomial.aeval_X, map_mul]
    exact mul_le_one' hP (homogeneous_form_eval_diophantine_approximation_main_2 n)

theorem aeval_close_to_eval_approximation_valuation_bounds_3 {K F : Type} [Field K] [Field F] [Algebra K F] (u : Valuation F Γ)
    (hK : ∀ k : K, u (algebraMap K F k) ≤ 1) (ev : Fin 3 → F) (homogeneous_form_eval_diophantine_approximation_main_2 : ∀ i, u (ev i) ≤ 1)
    (pt : Fin 3 → K) (existence_special_eigenvector : ∀ i, u (ev i - algebraMap K F (pt i)) < 1)
    (P : MvPolynomial (Fin 3) K) :
    u (MvPolynomial.aeval ev P - algebraMap K F (MvPolynomial.eval pt P)) < 1 := by
  obtain ⟨A, hA, -⟩ := taylor_expansion_three_vars pt P
  have h := congrArg (MvPolynomial.aeval ev) hA
  simp only [map_sub, map_sum, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C] at h
  rw [h, Fin.sum_univ_three]
  have hi : ∀ i, u ((ev i - algebraMap K F (pt i)) * MvPolynomial.aeval ev (A i)) < 1 := by
    intro i
    calc u ((ev i - algebraMap K F (pt i)) * MvPolynomial.aeval ev (A i))
        = u (ev i - algebraMap K F (pt i)) * u (MvPolynomial.aeval ev (A i)) := map_mul _ _ _
      _ ≤ u (ev i - algebraMap K F (pt i)) :=
          mul_le_of_le_one_right' (aeval_bounded_by_valuation u hK ev homogeneous_form_eval_diophantine_approximation_main_2 (A i))
      _ < 1 := existence_special_eigenvector i
  exact u.map_add_lt (u.map_add_lt (hi 0) (hi 1)) (hi 2)

theorem nonzero_element_valuation_one {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : theory_with_continuous_lub K u) {k : K} (hk : k ≠ 0) : u (algebraMap K F k) = 1 :=
  valuation_eq_one_from_vanishing ((Valuation.ne_zero_iff u).mpr ((_root_.map_ne_zero _).mpr hk)) (hu.1 _) (hu.2 k)

theorem log_nonneg_for_le_one {γ : Γ} (h0 : γ ≠ 0) (hlg : log_cubed_bound γ = 0) (h1 : γ ≤ 1) :
    0 ≤ valuation_int_part γ := by
  by_contra hneg
  have kernel_nonzero_3 : γ ≠ 1 := by
    rintro rfl
    rw [valuation_one_is_zero_valuation_uniqueness_convergence] at hneg
    exact hneg le_rfl
  have hlt : γ < 1 := lt_of_le_of_ne h1 kernel_nonzero_3
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hl : log_cubed_bound (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
    simp [log_cubed_bound]
  have ho : valuation_int_part (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
    simp [valuation_int_part]
  rw [hl] at hlg
  rw [ho] at hneg
  rw [WithZero.coe_lt_one, ← Multiplicative.toAdd_lt, toAdd_one, Prod.Lex.lt_iff] at hlt
  rcases hlt with h | ⟨_, h⟩
  · simp [hlg] at h
  · simp at h
    omega

theorem multiplicative_approximation_valuation_bounds_3 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    valuation_int_part (γ * δ) = valuation_int_part γ + valuation_int_part δ := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hδ
  have hw : ∀ w : Multiplicative (ℝ ×ₗ ℤ), valuation_int_part (w : Γ) = -(ofLex (Multiplicative.toAdd w)).2 := by
    intro w
    simp [valuation_int_part]
  rw [← WithZero.coe_mul, hw, hw, hw, toAdd_mul, ofLex_add, Prod.snd_add]
  ring

theorem nonvanishing_aeval_has_valuation_one {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : theory_with_continuous_lub K u) (ev : Fin 3 → F) (pt : Fin 3 → K)
    (box_extension_bound : ∀ P : MvPolynomial (Fin 3) K,
      u (MvPolynomial.aeval ev P - algebraMap K F (MvPolynomial.eval pt P)) < 1)
    (S : MvPolynomial (Fin 3) K) (hS : MvPolynomial.eval pt S ≠ 0) :
    u (MvPolynomial.aeval ev S) = 1 := by
  have h1 := nonzero_element_valuation_one (F := F) hu hS
  rw [← h1]
  apply u.map_eq_of_sub_lt
  rw [h1]
  exact box_extension_bound S

theorem valuation_factorization_lemma {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : theory_with_continuous_lub K u) (ev : Fin 3 → F) (pt : Fin 3 → K)
    (h0 : valuation_int_part (u (ev 0 - algebraMap K F (pt 0))) = 1)
    (hle : ∀ P : MvPolynomial (Fin 3) K, u (MvPolynomial.aeval ev P) ≤ 1)
    (box_extension_bound : ∀ P : MvPolynomial (Fin 3) K,
      u (MvPolynomial.aeval ev P - algebraMap K F (MvPolynomial.eval pt P)) < 1)
    (wronskian_valuation_bounds : MvPolynomial (Fin 3) K)
    (h1 : ev 1 - algebraMap K F (pt 1) =
      (ev 0 - algebraMap K F (pt 0)) * MvPolynomial.aeval ev wronskian_valuation_bounds)
    (B G2 : MvPolynomial (Fin 3) K) (hB : MvPolynomial.eval pt B ≠ 0)
    (h2 : (ev 2 - algebraMap K F (pt 2)) * MvPolynomial.aeval ev B =
      (ev 0 - algebraMap K F (pt 0)) * MvPolynomial.aeval ev G2) :
    ∀ N : ℕ, ∀ A : MvPolynomial (Fin 3) K, MvPolynomial.aeval ev A ≠ 0 →
      valuation_int_part (u (MvPolynomial.aeval ev A)) = N → ∃ k : ℕ, ∃ P S : MvPolynomial (Fin 3) K,
        MvPolynomial.eval pt P ≠ 0 ∧ MvPolynomial.eval pt S ≠ 0 ∧
        MvPolynomial.aeval ev A * MvPolynomial.aeval ev S =
          (ev 0 - algebraMap K F (pt 0)) ^ k * MvPolynomial.aeval ev P := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro A hA hN
  by_cases h_poly_coeff_nonneg : MvPolynomial.eval pt A = 0
  · obtain ⟨D, hD, -⟩ := taylor_expansion_three_vars pt A
    rw [h_poly_coeff_nonneg, map_zero, sub_zero] at hD
    have h_sigma_eval_sub := congrArg (MvPolynomial.aeval ev) hD
    simp only [map_add, map_sub, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      Fin.sum_univ_three] at h_sigma_eval_sub
    have hCe : MvPolynomial.aeval ev A * MvPolynomial.aeval ev B =
        (ev 0 - algebraMap K F (pt 0)) *
          MvPolynomial.aeval ev ((D 0 + wronskian_valuation_bounds * D 1) * B + G2 * D 2) := by
      simp only [map_add, map_mul]
      rw [h_sigma_eval_sub, h1]
      linear_combination (MvPolynomial.aeval ev (D 2)) * h2
    have he0 : ev 0 - algebraMap K F (pt 0) ≠ 0 := by
      intro h
      rw [h, map_zero] at h0
      simp [valuation_int_part] at h0
    have h_bounded_3 := nonvanishing_aeval_has_valuation_one hu ev pt box_extension_bound B hB
    have h_b_stable : MvPolynomial.aeval ev B ≠ 0 := by
      intro h
      rw [h, map_zero] at h_bounded_3
      exact zero_ne_one h_bounded_3
    have c_ne_top : MvPolynomial.aeval ev ((D 0 + wronskian_valuation_bounds * D 1) * B + G2 * D 2) ≠ 0 := by
      intro h
      rw [h, mul_zero] at hCe
      exact mul_ne_zero hA h_b_stable hCe
    have specialized_chart_implication := congrArg (fun y => valuation_int_part (u y)) hCe
    simp only [map_mul] at specialized_chart_implication
    rw [multiplicative_approximation_valuation_bounds_3 ((u.ne_zero_iff).mpr hA) ((u.ne_zero_iff).mpr h_b_stable),
      multiplicative_approximation_valuation_bounds_3 ((u.ne_zero_iff).mpr he0) ((u.ne_zero_iff).mpr c_ne_top), h_bounded_3,
      valuation_one_is_zero_valuation_uniqueness_convergence, h0, hN] at specialized_chart_implication
    have h_log_nonneg_8 := log_nonneg_for_le_one ((u.ne_zero_iff).mpr c_ne_top) (hu.1 _) (hle _)
    obtain ⟨k, P, S, hP, hS, hk⟩ := ih (N - 1) (by omega) _ c_ne_top (by omega)
    refine ⟨k + 1, P, S * B, hP, by simp [hS, hB], ?_⟩
    rw [map_mul]
    linear_combination (MvPolynomial.aeval ev S) * hCe + (ev 0 - algebraMap K F (pt 0)) * hk
  · exact ⟨0, A, 1, h_poly_coeff_nonneg, by simp, by simp⟩

theorem pderiv_coefficient_norm_bound_approximation_valuation_bounds_3 {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hint : ∀ m, ‖Φ.coeff m‖ ≤ 1) (house_one_le_one_house_function_and_theta_polynomials : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1)
    (q : Fin 3 → PadicAlgCl p) (hq : ∀ i, ‖q i‖ < 1) :
    ‖MvPolynomial.eval q (MvPolynomial.pderiv 2 Φ)‖ < 1 := by
  obtain ⟨r, hr0, hr1, r_in_unit_interval, hrq⟩ : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
      ‖Φ.coeff (Finsupp.single 2 1)‖ ≤ r ∧ ∀ i, ‖q i‖ ≤ r := by
    refine ⟨max ‖Φ.coeff (Finsupp.single 2 1)‖ (max ‖q 0‖ (max ‖q 1‖ ‖q 2‖)),
      by positivity, by simp [house_one_le_one_house_function_and_theta_polynomials, hq], le_max_left _ _, ?_⟩
    intro i
    fin_cases i <;> simp
  refine lt_of_le_of_lt ?_ hr1
  rw [MvPolynomial.eval_eq']
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr0 fun d _ => ?_
  rw [MvPolynomial.coeff_pderiv, norm_mul, norm_mul, norm_prod]
  have hc : ‖Φ.coeff (d + Finsupp.single 2 1)‖ ≤ 1 := hint _
  have hn : ‖((d 2 : PadicAlgCl p) + 1)‖ ≤ 1 := by
    have := IsUltrametricDist.norm_natCast_le_one (PadicAlgCl p) (d 2 + 1)
    push_cast at this
    exact this
  have hpr : ∀ i, ‖q i ^ d i‖ ≤ 1 := fun i => by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hq i).le
  by_cases hd : d = 0
  · subst hd
    simpa using r_in_unit_interval
  · obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
      by_contra h
      apply hd
      ext j
      by_contra hj
      exact h ⟨j, hj⟩
    have hpi : ‖q i ^ d i‖ ≤ r := by
      rw [norm_pow]
      exact (pow_le_of_le_one (norm_nonneg _) (hq i).le hi).trans (hrq i)
    have H_product_rule : ∏ j, ‖q j ^ d j‖ ≤ r := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      exact (mul_le_mul hpi (Finset.prod_le_one₀ (fun j _ => norm_nonneg _) fun j _ => hpr j)
        (Finset.prod_nonneg fun j _ => norm_nonneg _) hr0).trans_eq (mul_one r)
    calc _ ≤ 1 * 1 * r := by gcongr
      _ = r := by ring

theorem element_as_ratio_times_power {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : minimal_polynomial_condition_valuation_derivation_framework z c η Φ)
    {u : PadicAlgCl p → Valuation F Γ} (hu : ∀ a, stabilized_up_to_n c a → residue_conditions z η a (u a))
    {b t : PadicAlgCl p} (hb : stabilized_up_to_n c b) (ht : ‖t‖ < 1) (hbt : u b (η - algebraMap _ F t) < 1)
    (x : F) (hx : x ≠ 0) :
    ∃ n : ℤ, ∃ P S : MvPolynomial (Fin 3) (PadicAlgCl p),
      MvPolynomial.eval ![b, c / b, t] P ≠ 0 ∧ MvPolynomial.eval ![b, c / b, t] S ≠ 0 ∧
      x = (z - algebraMap _ F b) ^ n * MvPolynomial.aeval ![z, algebraMap _ F c / z, η] P /
        MvPolynomial.aeval ![z, algebraMap _ F c / z, η] S := by
  obtain ⟨hPl, h_val_ge_one, -⟩ := hu b hb
  have hconst : ∀ k : PadicAlgCl p, k ≠ 0 → u b (algebraMap _ F k) = 1 :=
    fun k hk => nonzero_element_valuation_one hPl hk
  have hK : ∀ k : PadicAlgCl p, u b (algebraMap _ F k) ≤ 1 := by
    intro k
    by_cases hk : k = 0
    · simp [hk]
    · rw [hconst k hk]
  have v_pos : z - algebraMap _ F b ≠ 0 := by
    intro h
    rw [h, map_zero] at h_val_ge_one
    simp [valuation_int_part] at h_val_ge_one
  have hzb : u b (z - algebraMap _ F b) < 1 :=
    valuation_lt_one_from_positive ((u b).ne_zero_iff.mpr v_pos) (hPl.1 _) (by rw [h_val_ge_one]; norm_num)
  have hz : u b z ≤ 1 := by
    have e : z = algebraMap _ F b + (z - algebraMap _ F b) := by ring
    rw [e]
    exact (u b).map_add_le (hK b) hzb.le
  have norm_nonneg_z : z ≠ 0 := hE.free.ne_zero
  have hcb : c = 0 ∨ b ≠ 0 := by
    rcases hb.2 with h | h
    · exact Or.inl h
    · right
      rintro rfl
      simp at h
      linarith [norm_nonneg c]
  have hcz : u b (algebraMap _ F c / z) ≤ 1 := by
    rcases hcb with hc | corollary_Q
    · simp [hc]
    · have hzu : u b z = 1 := by
        have e := (u b).map_eq_of_sub_lt (x := algebraMap _ F b) (y := z)
          (by rw [hconst b corollary_Q]; exact hzb)
        rw [e, hconst b corollary_Q]
      rw [map_div₀, hzu, div_one]
      exact hK c
  have hη : u b η ≤ 1 := by
    have e : η = algebraMap _ F t + (η - algebraMap _ F t) := by ring
    rw [e]
    exact (u b).map_add_le (hK t) hbt.le
  have h_algebra_map_diff : algebraMap _ F c / z - algebraMap _ F (c / b) =
      (z - algebraMap _ F b) * (-(algebraMap _ F c / z) * algebraMap _ F b⁻¹) := by
    rcases hcb with hc | corollary_Q
    · simp [hc]
    · have hb' : algebraMap (PadicAlgCl p) F b ≠ 0 := (_root_.map_ne_zero _).mpr corollary_Q
      rw [map_div₀, map_inv₀]
      field_simp
      ring
  have hX : u b (-(algebraMap _ F c / z) * algebraMap _ F b⁻¹) ≤ 1 := by
    rw [map_mul, Valuation.map_neg]
    exact mul_le_one' hcz (hK _)
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ i, u b (![z, algebraMap _ F c / z, η] i) ≤ 1 := by
    intro i
    fin_cases i
    · simpa using hz
    · simpa using hcz
    · simpa using hη
  have existence_special_eigenvector : ∀ i, u b (![z, algebraMap _ F c / z, η] i -
      algebraMap _ F (![b, c / b, t] i)) < 1 := by
    intro i
    fin_cases i
    · simpa using hzb
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [h_algebra_map_diff, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hX) hzb
    · simpa using hbt
  have hle := aeval_bounded_by_valuation (u b) hK _ homogeneous_form_eval_diophantine_approximation_main_2
  have box_extension_bound := aeval_close_to_eval_approximation_valuation_bounds_3 (u b) hK _ homogeneous_form_eval_diophantine_approximation_main_2 _ existence_special_eigenvector
  have h_mem_phi : MvPolynomial.eval ![b, c / b, t] Φ = t := by
    have h := box_extension_bound Φ
    rw [← hE.root] at h
    by_contra kernel_nonzero_3
    have hlt : u b (algebraMap _ F (MvPolynomial.eval ![b, c / b, t] Φ - t)) < 1 := by
      have e : algebraMap _ F (MvPolynomial.eval ![b, c / b, t] Φ - t) =
          (η - algebraMap _ F t) + -(η - algebraMap _ F (MvPolynomial.eval ![b, c / b, t] Φ)) := by
        rw [map_sub]
        ring
      rw [e]
      exact (u b).map_add_lt hbt (by rw [Valuation.map_neg]; exact h)
    rw [hconst _ (sub_ne_zero.mpr kernel_nonzero_3)] at hlt
    exact lt_irrefl _ hlt
  have h_ratio_lt_one : ‖c / b‖ < 1 := by
    rcases hb.2 with h | h
    · simp [h]
    · have h_exponent_pos : 0 < ‖b‖ := lt_of_le_of_lt (norm_nonneg c) h
      rw [norm_div, div_lt_one h_exponent_pos]
      exact h
  obtain ⟨taylor_expansion_result, h_taylor_remainder, h_taylor_exists⟩ := taylor_expansion_three_vars ![b, c / b, t] Φ
  have hβ : ‖MvPolynomial.eval ![b, c / b, t] (taylor_expansion_result 2)‖ < 1 := by
    rw [h_taylor_exists]
    refine pderiv_coefficient_norm_bound_approximation_valuation_bounds_3 Φ hE.int hE.one _ ?_
    intro i
    fin_cases i
    · simpa using hb.1
    · simpa using h_ratio_lt_one
    · simpa using ht
  have hB1 : MvPolynomial.eval ![b, c / b, t] (1 - taylor_expansion_result 2) ≠ 0 := by
    intro h
    rw [map_sub, map_one, sub_eq_zero] at h
    rw [← h, norm_one] at hβ
    exact lt_irrefl _ hβ
  have h_coeff_eq_9 : ![z, algebraMap _ F c / z, η] 1 - algebraMap _ F (![b, c / b, t] 1) =
      (![z, algebraMap _ F c / z, η] 0 - algebraMap _ F (![b, c / b, t] 0)) *
        MvPolynomial.aeval ![z, algebraMap _ F c / z, η]
          (-MvPolynomial.X 1 * MvPolynomial.C b⁻¹) := by
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, map_mul, map_neg,
      MvPolynomial.aeval_X, MvPolynomial.aeval_C]
    simpa using h_algebra_map_diff
  have h_phi_prop := congrArg (MvPolynomial.aeval ![z, algebraMap _ F c / z, η]) h_taylor_remainder
  simp only [map_add, map_sub, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
    h_mem_phi, Fin.sum_univ_three, ← hE.root] at h_phi_prop
  have h2' : (![z, algebraMap _ F c / z, η] 2 - algebraMap _ F (![b, c / b, t] 2)) *
      MvPolynomial.aeval ![z, algebraMap _ F c / z, η] (1 - taylor_expansion_result 2) =
      (![z, algebraMap _ F c / z, η] 0 - algebraMap _ F (![b, c / b, t] 0)) *
        MvPolynomial.aeval ![z, algebraMap _ F c / z, η]
          (taylor_expansion_result 0 + (-MvPolynomial.X 1 * MvPolynomial.C b⁻¹) * taylor_expansion_result 1) := by
    rw [map_sub, map_one, map_add, map_mul _ _ (taylor_expansion_result 1), mul_add, ← mul_assoc, ← h_coeff_eq_9]
    simp only [Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.tail_cons, Matrix.head_cons] at h_phi_prop ⊢
    linear_combination h_phi_prop
  have key := valuation_factorization_lemma hPl ![z, algebraMap _ F c / z, η] ![b, c / b, t]
    (by simpa using h_val_ge_one) hle box_extension_bound _ h_coeff_eq_9 _ _ hB1 h2'
  have hx' : x ∈ (PadicAlgCl p)⟮z, η⟯ := by
    rw [hE.gen]
    exact IntermediateField.mem_top
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hx'
  have hrange : Algebra.adjoin (PadicAlgCl p) {z, η} ≤
      (MvPolynomial.aeval (R := PadicAlgCl p) ![z, algebraMap _ F c / z, η]).range := by
    rw [Algebra.adjoin_le_iff]
    intro y hy
    rcases hy with rfl | rfl
    · exact (AlgHom.mem_range _).mpr ⟨MvPolynomial.X 0, by simp⟩
    · exact (AlgHom.mem_range _).mpr ⟨MvPolynomial.X 2, by simp⟩
  obtain ⟨A, rfl⟩ := (AlgHom.mem_range _).mp (hrange hr)
  obtain ⟨B, rfl⟩ := (AlgHom.mem_range _).mp (hrange hs)
  obtain ⟨h_poly_coeff_nonneg, hB0⟩ := div_ne_zero_iff.mp hx
  have hnn : ∀ Q : MvPolynomial (Fin 3) (PadicAlgCl p),
      MvPolynomial.aeval ![z, algebraMap _ F c / z, η] Q ≠ 0 →
      valuation_int_part (u b (MvPolynomial.aeval ![z, algebraMap _ F c / z, η] Q)) =
        ((valuation_int_part (u b (MvPolynomial.aeval ![z, algebraMap _ F c / z, η] Q))).toNat : ℤ) :=
    fun Q hQ => (Int.toNat_of_nonneg
      (log_nonneg_for_le_one ((u b).ne_zero_iff.mpr hQ) (hPl.1 _) (hle Q))).symm
  obtain ⟨k, valuation_subring_matrix_transfer, S1, hP1, hS1, e1⟩ := key _ A h_poly_coeff_nonneg (hnn A h_poly_coeff_nonneg)
  obtain ⟨j, lie_adjoint_and_bilinear_forms, kth_power_subalgebra_galois_action, hP2, hS2, e2⟩ := key _ B hB0 (hnn B hB0)
  simp only [Matrix.cons_val_zero] at e1 e2
  have kernel_nonzero_3 : ∀ Q : MvPolynomial (Fin 3) (PadicAlgCl p), MvPolynomial.eval ![b, c / b, t] Q ≠ 0 →
      MvPolynomial.aeval ![z, algebraMap _ F c / z, η] Q ≠ 0 := by
    intro Q hQ h
    have hu1 := nonvanishing_aeval_has_valuation_one hPl _ _ box_extension_bound Q hQ
    rw [h, map_zero] at hu1
    exact zero_ne_one hu1
  refine ⟨(k : ℤ) - j, valuation_subring_matrix_transfer * kth_power_subalgebra_galois_action, S1 * lie_adjoint_and_bilinear_forms, by simp [hP1, hS2], by simp [hS1, hP2], ?_⟩
  have eA : MvPolynomial.aeval ![z, algebraMap _ F c / z, η] A =
      (z - algebraMap _ F b) ^ k * MvPolynomial.aeval ![z, algebraMap _ F c / z, η] valuation_subring_matrix_transfer /
        MvPolynomial.aeval ![z, algebraMap _ F c / z, η] S1 := by
    rw [eq_div_iff (kernel_nonzero_3 S1 hS1)]
    exact e1
  have eB : MvPolynomial.aeval ![z, algebraMap _ F c / z, η] B =
      (z - algebraMap _ F b) ^ j * MvPolynomial.aeval ![z, algebraMap _ F c / z, η] lie_adjoint_and_bilinear_forms /
        MvPolynomial.aeval ![z, algebraMap _ F c / z, η] kth_power_subalgebra_galois_action := by
    rw [eq_div_iff (kernel_nonzero_3 kth_power_subalgebra_galois_action hS2)]
    exact e2
  have two_pow_le_bound := kernel_nonzero_3 lie_adjoint_and_bilinear_forms hP2
  have h_kernel_nonzero_2 := kernel_nonzero_3 S1 hS1
  have kernel_nonzero_result := kernel_nonzero_3 kth_power_subalgebra_galois_action hS2
  rw [eA, eB, zpow_sub₀ v_pos, zpow_natCast, zpow_natCast, map_mul, map_mul]
  field_simp

theorem log_le_implies_le_approximation_valuation_bounds_3_2 {γ γ' : Γ} (h0 : γ ≠ 0) (k_nonneg : γ' ≠ 0) (specialized_chart_implication : valuation_int_part γ = 0)
    (h_valuation_zero_4 : valuation_int_part γ' = 0) (h : log_cubed_bound γ ≤ log_cubed_bound γ') : γ ≤ γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp k_nonneg
  have hl : log_cubed_bound (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by simp [log_cubed_bound]
  have ho : valuation_int_part (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by simp [valuation_int_part]
  have hl' : log_cubed_bound (y : Γ) = (ofLex (Multiplicative.toAdd y)).1 := by simp [log_cubed_bound]
  have ho' : valuation_int_part (y : Γ) = -(ofLex (Multiplicative.toAdd y)).2 := by simp [valuation_int_part]
  rw [hl, hl'] at h
  rw [ho, neg_eq_zero] at specialized_chart_implication
  rw [ho', neg_eq_zero] at h_valuation_zero_4
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  rcases h.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, by rw [specialized_chart_implication, h_valuation_zero_4]⟩

theorem log_lt_implies_lt_approximation_valuation_bounds_3_2 {γ γ' : Γ} (h0 : γ ≠ 0) (k_nonneg : γ' ≠ 0) (specialized_chart_implication : valuation_int_part γ = 0)
    (h_valuation_zero_4 : valuation_int_part γ' = 0) (h : log_cubed_bound γ < log_cubed_bound γ') : γ < γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp k_nonneg
  have hl : log_cubed_bound (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by simp [log_cubed_bound]
  have hl' : log_cubed_bound (y : Γ) = (ofLex (Multiplicative.toAdd y)).1 := by simp [log_cubed_bound]
  rw [hl, hl'] at h
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff]
  exact Or.inl h

theorem norm_le_implies_valuation_le {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {w : Valuation F Γ} (specialized_chart_implication : ∀ g, valuation_int_part (w g) = 0)
    (hlg : ∀ t : PadicAlgCl p, log_cubed_bound (w (algebraMap _ F t)) = Real.log ‖t‖) {a a' : PadicAlgCl p}
    (h : ‖a‖ ≤ ‖a'‖) : w (algebraMap _ F a) ≤ w (algebraMap _ F a') := by
  by_cases ha : a = 0
  · rw [ha, map_zero, map_zero]
    exact zero_le
  have ha' : a' ≠ 0 := by
    rintro rfl
    rw [norm_zero] at h
    exact ha (norm_le_zero_iff.mp h)
  apply log_le_implies_le_approximation_valuation_bounds_3_2
  · simpa using ha
  · simpa using ha'
  · exact specialized_chart_implication _
  · exact specialized_chart_implication _
  · rw [hlg, hlg]
    exact Real.log_le_log (norm_pos_iff.mpr ha) h

theorem norm_lt_implies_valuation_lt {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {w : Valuation F Γ} (specialized_chart_implication : ∀ g, valuation_int_part (w g) = 0)
    (hlg : ∀ t : PadicAlgCl p, log_cubed_bound (w (algebraMap _ F t)) = Real.log ‖t‖) {a a' : PadicAlgCl p}
    (h : ‖a‖ < ‖a'‖) : w (algebraMap _ F a) < w (algebraMap _ F a') := by
  have ha' : a' ≠ 0 := by
    rintro rfl
    rw [norm_zero] at h
    exact absurd h (not_lt.mpr (norm_nonneg a))
  by_cases ha : a = 0
  · rw [ha, map_zero, map_zero]
    exact zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr ((_root_.map_ne_zero _).mpr ha'))
  apply log_lt_implies_lt_approximation_valuation_bounds_3_2
  · simpa using ha
  · simpa using ha'
  · exact specialized_chart_implication _
  · exact specialized_chart_implication _
  · rw [hlg, hlg]
    exact Real.log_lt_log (norm_pos_iff.mpr ha) h

theorem power_difference_bound_approximation_valuation_bounds_3 {F : Type} [Field F] (w : Valuation F Γ) {a b : F} {δ : Γ}
    (ha : w a ≤ 1) (hb : w b ≤ 1) (hab : w (a - b) ≤ δ) (k : ℕ) : w (a ^ k - b ^ k) ≤ δ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : a ^ (k + 1) - b ^ (k + 1) = a ^ k * (a - b) + (a ^ k - b ^ k) * b := by ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · rw [map_mul, map_pow]
      calc w a ^ k * w (a - b) ≤ 1 * δ := mul_le_mul' (pow_le_one' ha k) hab
        _ = δ := one_mul δ
    · rw [map_mul]
      calc w (a ^ k - b ^ k) * w b ≤ δ * 1 := mul_le_mul' ih hb
        _ = δ := mul_one δ

theorem power_difference_bound_scaled {F : Type} [Field F] (w : Valuation F Γ) {a b : F} {δ μ : Γ}
    (hμ : μ ≤ 1) (ha : w a ≤ μ) (hb : w b ≤ μ) (hab : w (a - b) ≤ δ) (k : ℕ) (hk : 2 ≤ k) :
    w (a ^ k - b ^ k) ≤ μ * δ := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have e : a ^ (j + 2) - b ^ (j + 2) = a ^ (j + 1) * (a - b) + (a ^ (j + 1) - b ^ (j + 1)) * b := by
    ring
  rw [e]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
  · rw [map_mul, map_pow]
    refine mul_le_mul' ?_ hab
    calc w a ^ (j + 1) = w a ^ j * w a := pow_succ _ _
      _ ≤ 1 * μ := mul_le_mul' (pow_le_one' (ha.trans hμ) j) ha
      _ = μ := one_mul μ
  · rw [map_mul, mul_comm]
    exact mul_le_mul' hb (power_difference_bound_approximation_valuation_bounds_3 w (ha.trans hμ) (hb.trans hμ) hab _)

theorem aeval_expansion_three_vars {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (x : Fin 3 → F) (P : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    MvPolynomial.aeval x P =
      ∑ m ∈ P.support, algebraMap _ F (P.coeff m) * ∏ i, x i ^ m i := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']

theorem monomial_difference_valuation_bound {F : Type} [Field F] (w : Valuation F Γ) {x y : Fin 3 → F} {δ : Γ}
    (hx : ∀ i, w (x i) ≤ 1) (hy : ∀ i, w (y i) ≤ 1) (hxy : ∀ i, w (x i - y i) ≤ δ)
    (m : Fin 3 →₀ ℕ) : w (∏ i, x i ^ m i - ∏ i, y i ^ m i) ≤ δ := by
  rw [Fin.prod_univ_three, Fin.prod_univ_three]
  have hA : ∀ i, w (x i ^ m i) ≤ 1 := fun i => by rw [map_pow]; exact pow_le_one' (hx i) _
  have hB : ∀ i, w (y i ^ m i) ≤ 1 := fun i => by rw [map_pow]; exact pow_le_one' (hy i) _
  have hD : ∀ i, w (x i ^ m i - y i ^ m i) ≤ δ := fun i =>
    power_difference_bound_approximation_valuation_bounds_3 w (hx i) (hy i) (hxy i) _
  have e : x 0 ^ m 0 * x 1 ^ m 1 * x 2 ^ m 2 - y 0 ^ m 0 * y 1 ^ m 1 * y 2 ^ m 2 =
      (x 0 ^ m 0 - y 0 ^ m 0) * (x 1 ^ m 1 * x 2 ^ m 2) +
        (y 0 ^ m 0 * (x 1 ^ m 1 - y 1 ^ m 1) * x 2 ^ m 2 +
          y 0 ^ m 0 * y 1 ^ m 1 * (x 2 ^ m 2 - y 2 ^ m 2)) := by ring
  rw [e]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
  · rw [map_mul, map_mul]
    calc w (x 0 ^ m 0 - y 0 ^ m 0) * (w (x 1 ^ m 1) * w (x 2 ^ m 2)) ≤ δ * (1 * 1) :=
          mul_le_mul' (hD 0) (mul_le_mul' (hA 1) (hA 2))
      _ = δ := by rw [mul_one, mul_one]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
  · rw [map_mul, map_mul]
    calc w (y 0 ^ m 0) * w (x 1 ^ m 1 - y 1 ^ m 1) * w (x 2 ^ m 2) ≤ 1 * δ * 1 :=
          mul_le_mul' (mul_le_mul' (hB 0) (hD 1)) (hA 2)
      _ = δ := by rw [mul_one, one_mul]
  · rw [map_mul, map_mul]
    calc w (y 0 ^ m 0) * w (y 1 ^ m 1) * w (x 2 ^ m 2 - y 2 ^ m 2) ≤ 1 * 1 * δ :=
          mul_le_mul' (mul_le_mul' (hB 0) (hB 1)) (hD 2)
      _ = δ := by rw [one_mul, one_mul]

theorem aeval_difference_valuation_bound_approximation_valuation_bounds_3 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (w : Valuation F Γ) {x y : Fin 3 → F} {δ B : Γ}
    (hx : ∀ i, w (x i) ≤ 1) (hy : ∀ i, w (y i) ≤ 1) (hxy : ∀ i, w (x i - y i) ≤ δ)
    (P : MvPolynomial (Fin 3) (PadicAlgCl p)) (hB : ∀ m, w (algebraMap _ F (P.coeff m)) ≤ B) :
    w (MvPolynomial.aeval x P - MvPolynomial.aeval y P) ≤ B * δ := by
  rw [aeval_expansion_three_vars, aeval_expansion_three_vars, ← Finset.sum_sub_distrib]
  apply Valuation.map_sum_le
  intro m _
  rw [← mul_sub, map_mul]
  exact mul_le_mul' (hB m) (monomial_difference_valuation_bound w hx hy hxy m)

theorem coeff_norm_bounded_by_element {p : ℕ} [Fact p.Prime] (P : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    ∃ M : PadicAlgCl p, M ≠ 0 ∧ ∀ m, ‖P.coeff m‖ ≤ ‖M‖ := by
  by_cases h : P.support.Nonempty
  · obtain ⟨m0, hm0, hmax⟩ := P.support.exists_max_image (fun m => ‖P.coeff m‖) h
    refine ⟨P.coeff m0, MvPolynomial.mem_support_iff.mp hm0, fun m => ?_⟩
    by_cases hm : m ∈ P.support
    · exact hmax m hm
    · rw [MvPolynomial.notMem_support_iff.mp hm, norm_zero]
      exact norm_nonneg _
  · refine ⟨1, one_ne_zero, fun m => ?_⟩
    have hm : m ∉ P.support := fun hm => h ⟨m, hm⟩
    rw [MvPolynomial.notMem_support_iff.mp hm, norm_zero]
    exact norm_nonneg _

theorem aeval_eq_eval_algebra_map_approximation_valuation_bounds_3 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (b e t : PadicAlgCl p) (P : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    MvPolynomial.aeval ![algebraMap _ F b, algebraMap _ F e, algebraMap _ F t] P =
      algebraMap _ F (MvPolynomial.eval ![b, e, t] P) := by
  have h : ![algebraMap _ F b, algebraMap _ F e, algebraMap _ F t] =
      algebraMap (PadicAlgCl p) F ∘ ![b, e, t] := by
    funext i
    fin_cases i <;> rfl
  rw [h, MvPolynomial.aeval_algebraMap_apply]
  congr 1

theorem max_inequality_simplification {δ μ γ : Γ} (hμ : μ < 1) (h : δ ≤ max (μ * δ) γ) : δ ≤ γ := by
  by_contra hlt
  rw [not_le] at hlt
  rcases le_total (μ * δ) γ with hm | hm
  · rw [max_eq_right hm] at h
    exact absurd h (not_le.mpr hlt)
  · rw [max_eq_left hm] at h
    have hδ : 0 < δ := lt_of_le_of_lt zero_le hlt
    exact absurd h (not_le.mpr (mul_lt_of_lt_one_left hδ hμ))

theorem aeval_lipschitz_in_last_variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (w : Valuation F Γ) {a0 a1 e e' : F} {μ : Γ} (hμ : μ ≤ 1)
    (h0 : w a0 ≤ μ) (h1 : w a1 ≤ μ) (he : w e ≤ μ) (coroot_commutes_with_other_e : w e' ≤ μ)
    (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) (hint : ∀ m, w (algebraMap _ F (Φ.coeff m)) ≤ 1)
    (house_one_le_one_house_function_and_theta_polynomials : w (algebraMap _ F (Φ.coeff (Finsupp.single 2 1))) ≤ μ) :
    w (MvPolynomial.aeval ![a0, a1, e] Φ - MvPolynomial.aeval ![a0, a1, e'] Φ) ≤
      μ * w (e - e') := by
  rw [aeval_expansion_three_vars, aeval_expansion_three_vars, ← Finset.sum_sub_distrib]
  apply Valuation.map_sum_le
  intro m _
  have house_pow_le_pow_house : ∀ (a : F) (k : ℕ), w a ≤ μ → k ≠ 0 → w (a ^ k) ≤ μ := fun a k ha hk => by
    rw [map_pow]
    exact (pow_le_of_le_one zero_le (ha.trans hμ) hk).trans ha
  have one_le_dim : ∀ (a : F) (k : ℕ), w a ≤ μ → w (a ^ k) ≤ 1 := fun a k ha => by
    rw [map_pow]
    exact pow_le_one' (ha.trans hμ) k
  have e1 : algebraMap _ F (Φ.coeff m) * ∏ i, ![a0, a1, e] i ^ m i -
      algebraMap _ F (Φ.coeff m) * ∏ i, ![a0, a1, e'] i ^ m i =
      algebraMap _ F (Φ.coeff m) * (a0 ^ m 0 * a1 ^ m 1) * (e ^ m 2 - e' ^ m 2) := by
    simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [e1, map_mul, map_mul]
  by_cases h2 : m 2 = 0
  · simp [h2]
  have hd := power_difference_bound_approximation_valuation_bounds_3 w (he.trans hμ) (coroot_commutes_with_other_e.trans hμ) le_rfl (m 2)
  by_cases height_zero_one_bound : m 0 = 0 ∧ m 1 = 0
  · rw [height_zero_one_bound.1, height_zero_one_bound.2, pow_zero, pow_zero, mul_one, map_one, mul_one]
    by_cases h21 : m 2 = 1
    · have hm : m = Finsupp.single 2 1 := by
        ext i
        fin_cases i
        · simp [height_zero_one_bound.1]
        · simp [height_zero_one_bound.2]
        · simp [h21]
      rw [h21, pow_one, pow_one]
      rw [hm]
      exact mul_le_mul' house_one_le_one_house_function_and_theta_polynomials le_rfl
    · calc w (algebraMap _ F (Φ.coeff m)) * w (e ^ m 2 - e' ^ m 2) ≤ 1 * (μ * w (e - e')) :=
            mul_le_mul' (hint m) (power_difference_bound_scaled w hμ he coroot_commutes_with_other_e le_rfl _ (by omega))
        _ = μ * w (e - e') := one_mul _
  · have hA : w (a0 ^ m 0 * a1 ^ m 1) ≤ μ := by
      rw [map_mul]
      by_cases hm0 : m 0 = 0
      · have hm1 : m 1 ≠ 0 := fun h => height_zero_one_bound ⟨hm0, h⟩
        calc w (a0 ^ m 0) * w (a1 ^ m 1) ≤ 1 * μ :=
              mul_le_mul' (one_le_dim a0 _ h0) (house_pow_le_pow_house a1 _ h1 hm1)
          _ = μ := one_mul _
      · calc w (a0 ^ m 0) * w (a1 ^ m 1) ≤ μ * 1 :=
              mul_le_mul' (house_pow_le_pow_house a0 _ h0 hm0) (one_le_dim a1 _ h1)
          _ = μ := mul_one _
    calc w (algebraMap _ F (Φ.coeff m)) * w (a0 ^ m 0 * a1 ^ m 1) * w (e ^ m 2 - e' ^ m 2) ≤
          1 * μ * w (e - e') := mul_le_mul' (mul_le_mul' (hint m) hA) hd
      _ = μ * w (e - e') := by rw [one_mul]

theorem aeval_eval_close_under_approximation {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z η : F} {c b t : PadicAlgCl p} {u : Valuation F Γ} (hu : residue_conditions z η b u) (hb : stabilized_up_to_n c b)
    (hbt : u (η - algebraMap _ F t) < 1) (P : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    u (MvPolynomial.aeval ![z, algebraMap _ F c / z, η] P -
      algebraMap _ F (MvPolynomial.eval ![b, c / b, t] P)) < 1 := by
  obtain ⟨⟨hlg, specialized_chart_implication⟩, hzb, -⟩ := hu
  have hc1 : ∀ a : PadicAlgCl p, a ≠ 0 → u (algebraMap _ F a) = 1 := fun a ha =>
    valuation_eq_one_from_vanishing ((Valuation.ne_zero_iff u).mpr ((_root_.map_ne_zero _).mpr ha)) (hlg _)
      (specialized_chart_implication a)
  have hcle : ∀ a : PadicAlgCl p, u (algebraMap _ F a) ≤ 1 := fun a => by
    by_cases ha : a = 0
    · rw [ha, map_zero, map_zero]
      exact zero_le
    · exact (hc1 a ha).le
  have v_pos : u (z - algebraMap _ F b) ≠ 0 := by
    intro h
    rw [h] at hzb
    simp [valuation_int_part] at hzb
  have one_le_w_val : u (z - algebraMap _ F b) < 1 :=
    valuation_lt_one_from_positive v_pos (hlg _) (by rw [hzb]; norm_num)
  have hz : u z ≤ 1 := by
    have e : z = (z - algebraMap _ F b) + algebraMap _ F b := by ring
    rw [e]
    exact le_trans (Valuation.map_add _ _ _) (max_le one_le_w_val.le (hcle b))
  have hη : u η ≤ 1 := by
    have e : η = (η - algebraMap _ F t) + algebraMap _ F t := by ring
    rw [e]
    exact le_trans (Valuation.map_add _ _ _) (max_le hbt.le (hcle t))
  have hcz : u (algebraMap _ F c / z) ≤ 1 ∧
      u (algebraMap _ F c / z - algebraMap _ F (c / b)) < 1 := by
    by_cases hc0 : c = 0
    · simp [hc0]
    have corollary_Q : b ≠ 0 := by
      rintro rfl
      rcases hb.2 with h | h
      · exact hc0 h
      · rw [norm_zero] at h
        exact absurd h (not_lt.mpr (norm_nonneg c))
    have evaluation_degree_bound_weighted_homogeneity_evaluation_integral : u z = 1 := by
      have e : z = algebraMap _ F b + (z - algebraMap _ F b) := by ring
      rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [hc1 b corollary_Q]; exact one_le_w_val), hc1 b corollary_Q]
    have norm_nonneg_z : z ≠ 0 := fun h => by rw [h, map_zero] at evaluation_degree_bound_weighted_homogeneity_evaluation_integral; exact zero_ne_one evaluation_degree_bound_weighted_homogeneity_evaluation_integral
    have b_zero_eq : algebraMap (PadicAlgCl p) F b ≠ 0 := (_root_.map_ne_zero _).mpr corollary_Q
    refine ⟨by rw [map_div₀, evaluation_degree_bound_weighted_homogeneity_evaluation_integral, div_one]; exact hcle c, ?_⟩
    have e : algebraMap _ F c / z - algebraMap _ F (c / b) =
        algebraMap _ F c * (algebraMap _ F b - z) / (z * algebraMap _ F b) := by
      rw [map_div₀]
      field_simp
    rw [e, map_div₀, map_mul, map_mul, evaluation_degree_bound_weighted_homogeneity_evaluation_integral, hc1 b corollary_Q, hc1 c hc0, Valuation.map_sub_swap]
    simpa using one_le_w_val
  have hx : ∀ i, u (![z, algebraMap _ F c / z, η] i) ≤ 1 := by
    intro i
    fin_cases i
    exacts [hz, hcz.1, hη]
  have hy : ∀ i, u (![algebraMap _ F b, algebraMap _ F (c / b), algebraMap _ F t] i) ≤ 1 := by
    intro i
    fin_cases i
    exacts [hcle _, hcle _, hcle _]
  have hxy : ∀ i, u (![z, algebraMap _ F c / z, η] i -
      ![algebraMap _ F b, algebraMap _ F (c / b), algebraMap _ F t] i) ≤
      max (u (z - algebraMap _ F b)) (max (u (algebraMap _ F c / z - algebraMap _ F (c / b)))
        (u (η - algebraMap _ F t))) := by
    intro i
    fin_cases i
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  rw [← aeval_eq_eval_algebra_map_approximation_valuation_bounds_3]
  refine lt_of_le_of_lt (aeval_difference_valuation_bound_approximation_valuation_bounds_3 u hx hy hxy P (B := 1) fun m => hcle _) ?_
  rw [one_mul]
  exact max_lt one_le_w_val (max_lt hcz.2 hbt)

theorem eval_at_exact_point_equals_t {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : minimal_polynomial_condition_valuation_derivation_framework z c η Φ) {b t : PadicAlgCl p} {u : Valuation F Γ} (hu : residue_conditions z η b u)
    (hb : stabilized_up_to_n c b) (hbt : u (η - algebraMap _ F t) < 1) :
    MvPolynomial.eval ![b, c / b, t] Φ = t := by
  have h1 := aeval_eval_close_under_approximation hu hb hbt Φ
  rw [← hE.root] at h1
  by_contra kernel_nonzero_3
  have hne' : MvPolynomial.eval ![b, c / b, t] Φ - t ≠ 0 := sub_ne_zero.mpr kernel_nonzero_3
  have boolean_component_weight : u (algebraMap _ F (MvPolynomial.eval ![b, c / b, t] Φ - t)) = 1 :=
    valuation_eq_one_from_vanishing ((Valuation.ne_zero_iff u).mpr ((_root_.map_ne_zero _).mpr hne'))
      (hu.1.1 _) (hu.1.2 _)
  have e : algebraMap _ F (MvPolynomial.eval ![b, c / b, t] Φ - t) =
      (η - algebraMap _ F t) - (η - algebraMap _ F (MvPolynomial.eval ![b, c / b, t] Φ)) := by
    rw [map_sub]
    ring
  have h2 := Valuation.map_sub u (η - algebraMap _ F t)
    (η - algebraMap _ F (MvPolynomial.eval ![b, c / b, t] Φ))
  rw [← e, boolean_component_weight] at h2
  exact absurd h2 (not_le.mpr (max_lt hbt h1))

theorem approximation_valuation_and_order_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : minimal_polynomial_condition_valuation_derivation_framework z c η Φ) {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    {u : PadicAlgCl p → Valuation F Γ} (boolean_component_weight : ∀ a ρ, good_sequence_properties c a ρ → valuation_conditions_valuation_uniqueness_convergence z η a ρ (v a ρ))
    (hu : ∀ a, stabilized_up_to_n c a → residue_conditions z η a (u a))
    {b t : PadicAlgCl p} (hb : stabilized_up_to_n c b) (ht : ‖t‖ < 1) (hbt : u b (η - algebraMap _ F t) < 1)
    (P : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    u b (MvPolynomial.aeval ![z, algebraMap _ F c / z, η] P - algebraMap _ F (MvPolynomial.eval ![b, c / b, t] P)) < 1 ∧
      ∀ ε : PadicAlgCl p, ε ≠ 0 → ∃ r : ℝ, 0 < r ∧ ∀ s, good_sequence_properties c b s → ‖s‖ < r →
        v b s (MvPolynomial.aeval ![z, algebraMap _ F c / z, η] P - algebraMap _ F (MvPolynomial.eval ![b, c / b, t] P)) < v b s (algebraMap _ F ε) := by
  refine ⟨aeval_eval_close_under_approximation (hu b hb) hb hbt P, ?_⟩
  intro ε hε
  have eval_exact_point_eq := eval_at_exact_point_equals_t hE (hu b hb) hb hbt
  obtain ⟨M, omega1_relation, hM⟩ := coeff_norm_bounded_by_element P
  obtain ⟨C1, ring_hom_injective, h_norm_bound_7⟩ : ∃ C1 : PadicAlgCl p, 1 ≤ ‖C1‖ ∧ ‖c / b ^ 2‖ ≤ ‖C1‖ := by
    by_cases h : ‖c / b ^ 2‖ ≤ 1
    · exact ⟨1, by simp, by simpa using h⟩
    · exact ⟨c / b ^ 2, (not_le.mp h).le, le_rfl⟩
  have m_pos_x : 0 < ‖M‖ := norm_pos_iff.mpr omega1_relation
  have h_c1_pos : 0 < ‖C1‖ := lt_of_lt_of_le one_pos ring_hom_injective
  have h_eps_pos : 0 < ‖ε‖ := norm_pos_iff.mpr hε
  have hcb : ‖c / b‖ < 1 := by
    by_cases hc0 : c = 0
    · simp [hc0]
    have corollary_Q : b ≠ 0 := by
      rintro rfl
      rcases hb.2 with h | h
      · exact hc0 h
      · rw [norm_zero] at h
        exact absurd h (not_lt.mpr (norm_nonneg c))
    rw [norm_div]
    exact (div_lt_one (norm_pos_iff.mpr corollary_Q)).mpr (hb.2.resolve_left hc0)
  refine ⟨min (‖ε‖ / (‖M‖ * ‖C1‖)) (if b = 0 then 1 else ‖b‖), ?_, ?_⟩
  · apply lt_min (by positivity)
    split_ifs with corollary_Q
    · exact one_pos
    · exact norm_pos_iff.mpr corollary_Q
  intro s hs hsr
  obtain ⟨specialized_chart_implication, hlg, height_one_integral_cond, h_lift_root⟩ := boolean_component_weight b s hs
  have hs0 : s ≠ 0 := hs.2.1
  have hs1 : ‖s‖ < 1 := hs.2.2.1
  have h_second_component_2 : ‖s‖ < ‖ε‖ / (‖M‖ * ‖C1‖) := lt_of_lt_of_le hsr (min_le_left _ _)
  have h_j_bound_2 : ∀ a : PadicAlgCl p, ‖a‖ < 1 → v b s (algebraMap _ F a) < 1 := fun a ha => by
    have h := norm_lt_implies_valuation_lt specialized_chart_implication hlg (a := a) (a' := 1) (by rwa [norm_one])
    rwa [map_one, map_one] at h
  have h_val_bound_6 : ∀ a : PadicAlgCl p, ‖a‖ ≤ 1 → v b s (algebraMap _ F a) ≤ 1 := fun a ha => by
    have h := norm_le_implies_valuation_le specialized_chart_implication hlg (a := a) (a' := 1) (by rwa [norm_one])
    rwa [map_one, map_one] at h
  have hzb : v b s (z - algebraMap _ F b) = v b s (algebraMap _ F s) := by
    have hg := height_one_integral_cond X
    rw [aeval_X, support_X, Finset.sup_singleton, coeff_X_one, map_one, map_one] at hg
    have hs' : algebraMap (PadicAlgCl p) F s ≠ 0 := (_root_.map_ne_zero _).mpr hs0
    have e : z - algebraMap _ F b =
        (z - algebraMap _ F b) / algebraMap _ F s * algebraMap _ F s := by
      field_simp
    rw [e, map_mul, hg, one_mul]
  have hsC : ‖s‖ ≤ ‖s * C1‖ := by
    rw [norm_mul]
    exact le_mul_of_one_le_right (norm_nonneg _) ring_hom_injective
  have moller_character_formula : v b s (z - algebraMap _ F b) ≤ v b s (algebraMap _ F (s * C1)) := by
    rw [hzb]
    exact norm_le_implies_valuation_le specialized_chart_implication hlg hsC
  have hz : v b s z < 1 := by
    have e : z = (z - algebraMap _ F b) + algebraMap _ F b := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _)
      (max_lt (by rw [hzb]; exact h_j_bound_2 s hs1) (h_j_bound_2 b hb.1))
  have hc : v b s (algebraMap _ F c / z) < 1 ∧ v b s (algebraMap _ F c / z -
      algebraMap _ F (c / b)) ≤ v b s (algebraMap _ F (s * C1)) := by
    by_cases hc0 : c = 0
    · simp [hc0]
    have corollary_Q : b ≠ 0 := by
      rintro rfl
      rcases hb.2 with h | h
      · exact hc0 h
      · rw [norm_zero] at h
        exact absurd h (not_lt.mpr (norm_nonneg c))
    have quadratic_form_bound_by_rank : ‖s‖ < ‖b‖ := by
      have h : min (‖ε‖ / (‖M‖ * ‖C1‖)) (if b = 0 then 1 else ‖b‖) ≤ ‖b‖ := by
        simp only [corollary_Q, ↓reduceIte]
        exact min_le_right _ _
      exact lt_of_lt_of_le hsr h
    have evaluation_degree_bound_weighted_homogeneity_evaluation_integral : v b s z = v b s (algebraMap _ F b) := by
      have e : z = algebraMap _ F b + (z - algebraMap _ F b) := by ring
      rw [e, Valuation.map_add_eq_of_lt_left _
        (by rw [hzb]; exact norm_lt_implies_valuation_lt specialized_chart_implication hlg quadratic_form_bound_by_rank)]
    have valuation_ne_zero : v b s (algebraMap _ F b) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr corollary_Q)
    have norm_nonneg_z : z ≠ 0 := by
      intro h
      rw [h, map_zero] at evaluation_degree_bound_weighted_homogeneity_evaluation_integral
      exact valuation_ne_zero evaluation_degree_bound_weighted_homogeneity_evaluation_integral.symm
    have b_zero_eq : algebraMap (PadicAlgCl p) F b ≠ 0 := (_root_.map_ne_zero _).mpr corollary_Q
    constructor
    · rw [map_div₀, evaluation_degree_bound_weighted_homogeneity_evaluation_integral, ← map_div₀, ← map_div₀]
      exact h_j_bound_2 _ hcb
    · have e : algebraMap _ F c / z - algebraMap _ F (c / b) =
          algebraMap _ F (c / b ^ 2) * (algebraMap _ F b - z) * (algebraMap _ F b / z) := by
        rw [map_div₀, map_div₀, map_pow]
        field_simp
      rw [e, map_mul, map_mul, Valuation.map_sub_swap, hzb, map_div₀ (v b s), evaluation_degree_bound_weighted_homogeneity_evaluation_integral,
        div_self valuation_ne_zero, mul_one, ← map_mul (v b s), ← map_mul (algebraMap (PadicAlgCl p) F)]
      apply norm_le_implies_valuation_le specialized_chart_implication hlg
      rw [norm_mul, norm_mul, mul_comm ‖c / b ^ 2‖]
      exact mul_le_mul_of_nonneg_left h_norm_bound_7 (norm_nonneg _)
  have prop_2 : ∀ m, v b s (algebraMap _ F (Φ.coeff m)) ≤ 1 := fun m => h_val_bound_6 _ (hE.int m)
  have hy : ∀ i, v b s (![algebraMap _ F b, algebraMap _ F (c / b), algebraMap _ F t] i) ≤ 1 := by
    intro i
    fin_cases i
    exacts [(h_j_bound_2 b hb.1).le, (h_j_bound_2 _ hcb).le, (h_j_bound_2 t ht).le]
  have h_eta_bound_3 : v b s (η - algebraMap _ F t) ≤ v b s (algebraMap _ F (s * C1)) := by
    obtain ⟨μ, hμ, h0, h1, he, coroot_commutes_with_other_e, house_one_le_one_house_function_and_theta_polynomials⟩ : ∃ μ : Γ, μ < 1 ∧ v b s z ≤ μ ∧
        v b s (algebraMap _ F c / z) ≤ μ ∧ v b s η ≤ μ ∧ v b s (algebraMap _ F t) ≤ μ ∧
        v b s (algebraMap _ F (Φ.coeff (Finsupp.single 2 1))) ≤ μ :=
      ⟨max (max (v b s z) (v b s (algebraMap _ F c / z))) (max (v b s η)
        (max (v b s (algebraMap _ F t)) (v b s (algebraMap _ F (Φ.coeff (Finsupp.single 2 1)))))),
        max_lt (max_lt hz hc.1) (max_lt h_lift_root (max_lt (h_j_bound_2 t ht) (h_j_bound_2 _ hE.one))),
        (le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
        (le_max_left _ _).trans (le_max_right _ _),
        ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _),
        ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)⟩
    have hD1 := aeval_lipschitz_in_last_variable (v b s) hμ.le h0 h1 he coroot_commutes_with_other_e Φ prop_2 house_one_le_one_house_function_and_theta_polynomials
    have hx' : ∀ i, v b s (![z, algebraMap _ F c / z, algebraMap _ F t] i) ≤ 1 := by
      intro i
      fin_cases i
      exacts [hz.le, hc.1.le, (h_j_bound_2 t ht).le]
    have hxy' : ∀ i, v b s (![z, algebraMap _ F c / z, algebraMap _ F t] i -
        ![algebraMap _ F b, algebraMap _ F (c / b), algebraMap _ F t] i) ≤
        v b s (algebraMap _ F (s * C1)) := by
      intro i
      fin_cases i
      · exact moller_character_formula
      · exact hc.2
      · show v b s (algebraMap _ F t - algebraMap _ F t) ≤ _
        rw [sub_self, map_zero]
        exact zero_le
    have local_cont_diff_congruence_2 := aeval_difference_valuation_bound_approximation_valuation_bounds_3 (v b s) hx' hy hxy' Φ (B := 1) prop_2
    rw [aeval_eq_eval_algebra_map_approximation_valuation_bounds_3, eval_exact_point_eq, one_mul] at local_cont_diff_congruence_2
    apply max_inequality_simplification hμ
    have e : η - algebraMap _ F t = (MvPolynomial.aeval ![z, algebraMap _ F c / z, η] Φ -
        MvPolynomial.aeval ![z, algebraMap _ F c / z, algebraMap _ F t] Φ) +
        (MvPolynomial.aeval ![z, algebraMap _ F c / z, algebraMap _ F t] Φ -
          algebraMap _ F t) := by
      rw [← hE.root]
      ring
    exact le_trans (le_of_eq (congrArg (v b s) e))
      (le_trans (Valuation.map_add _ _ _) (max_le_max hD1 local_cont_diff_congruence_2))
  have hx : ∀ i, v b s (![z, algebraMap _ F c / z, η] i) ≤ 1 := by
    intro i
    fin_cases i
    exacts [hz.le, hc.1.le, h_lift_root.le]
  have hxy : ∀ i, v b s (![z, algebraMap _ F c / z, η] i -
      ![algebraMap _ F b, algebraMap _ F (c / b), algebraMap _ F t] i) ≤
      v b s (algebraMap _ F (s * C1)) := by
    intro i
    fin_cases i
    exacts [moller_character_formula, hc.2, h_eta_bound_3]
  have hB : ∀ m, v b s (algebraMap _ F (P.coeff m)) ≤ v b s (algebraMap _ F M) := fun m =>
    norm_le_implies_valuation_le specialized_chart_implication hlg (hM m)
  rw [← aeval_eq_eval_algebra_map_approximation_valuation_bounds_3]
  refine lt_of_le_of_lt (aeval_difference_valuation_bound_approximation_valuation_bounds_3 (v b s) hx hy hxy P hB) ?_
  rw [← map_mul (v b s), ← map_mul (algebraMap (PadicAlgCl p) F)]
  apply norm_lt_implies_valuation_lt specialized_chart_implication hlg
  rw [norm_mul, norm_mul]
  have h := (lt_div_iff₀ (by positivity)).mp h_second_component_2
  calc ‖M‖ * (‖s‖ * ‖C1‖) = ‖s‖ * (‖M‖ * ‖C1‖) := by ring
    _ < ‖ε‖ := h


theorem valuation_of_integer_power_approximation_valuation_bounds_3 {γ : Γ} (h0 : γ ≠ 0) (n : ℤ) : valuation_int_part (γ ^ n) = n * valuation_int_part γ := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  rw [← WithZero.coe_zpow]
  have h1 : valuation_int_part ((x ^ n : Multiplicative (ℝ ×ₗ ℤ)) : Γ) =
      -(ofLex (Multiplicative.toAdd (x ^ n))).2 := by
    unfold valuation_int_part
    rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
  have h2 : valuation_int_part (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
    unfold valuation_int_part
    rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
  rw [h1, h2, toAdd_zpow]
  change -(n • ofLex (Multiplicative.toAdd x)).2 = n * -(ofLex (Multiplicative.toAdd x)).2
  rw [Prod.smul_snd, smul_eq_mul]
  ring

theorem algebra_map_nonzero_valuation_one {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {u : Valuation F Γ} (hu : theory_with_continuous_lub (PadicAlgCl p) u)
    {k : PadicAlgCl p} (hk : k ≠ 0) : u (algebraMap _ F k) = 1 := by
  have h0 : u (algebraMap _ F k) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr hk
  exact valuation_eq_one_from_vanishing h0 (hu.1 _) (hu.2 k)

theorem valuation_ratio_less_than_one {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (h : w x < w y) : w (x / y) < 1 := by
  have hy : w y ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
  rw [map_div₀]
  exact (div_lt_one₀ (zero_lt_iff.mpr hy)).mpr h

theorem ratio_rewriting_identity {F : Type} [Field F] (Y P S p s : F) (hY : Y ≠ 0) (hS : S ≠ 0)
    (hp : p ≠ 0) (hs : s ≠ 0) :
    Y * P / S / (p / s * Y) - 1 = (1 + (P - p) / p) / (1 + (S - s) / s) - 1 := by
  congr 1
  rw [sub_div, sub_div, div_self hp, div_self hs, add_sub_cancel, add_sub_cancel]
  field_simp

theorem ratio_perturbation_valuation_bound {F : Type} [Field F] (w : Valuation F Γ) {X Y : F}
    (hX : w X < 1) (hY : w Y < 1) : w ((1 + X) / (1 + Y) - 1) < 1 := by
  have h1 : w (1 + Y) = 1 := Valuation.map_one_add_of_lt w hY
  have h0 : 1 + Y ≠ 0 := by
    intro h
    rw [h, map_zero] at h1
    exact zero_ne_one h1
  have he : (1 + X) / (1 + Y) - 1 = (X - Y) / (1 + Y) := by
    rw [div_sub_one h0]
    ring
  rw [he, map_div₀, h1, div_one]
  exact Valuation.map_sub_lt w hX hY

theorem existence_of_normalizing_constant {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : minimal_polynomial_condition_valuation_derivation_framework z c η Φ) {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    {u : PadicAlgCl p → Valuation F Γ} (boolean_component_weight : ∀ a ρ, good_sequence_properties c a ρ → valuation_conditions_valuation_uniqueness_convergence z η a ρ (v a ρ))
    (hu : ∀ a, stabilized_up_to_n c a → residue_conditions z η a (u a)) {a : PadicAlgCl p} (ha : stabilized_up_to_n c a)
    (g : F) (hg : g ≠ 0) : ∃ κ : PadicAlgCl p, κ ≠ 0 ∧ ∃ r : ℝ, 0 < r ∧
      (∀ ρ, good_sequence_properties c a ρ → ‖ρ‖ < r →
        v a ρ (g / (algebraMap _ F κ * (z - algebraMap _ F a) ^ valuation_int_part (u a g)) - 1) < 1) ∧
      u a (g / (algebraMap _ F κ * (z - algebraMap _ F a) ^ valuation_int_part (u a g)) - 1) < 1 := by
  obtain ⟨intertwining_structured_decomposition_partition_3, h_val_ge_one, t, ht, hat⟩ := hu a ha
  obtain ⟨n, P, S, hP, hS, h_estimate⟩ := element_as_ratio_times_power hE hu ha ht hat g hg
  obtain ⟨surj_witness, h_matrix_identity⟩ := approximation_valuation_and_order_bound hE boolean_component_weight hu ha ht hat P
  obtain ⟨cover_by_balls, h_span_eq_germ_submodule⟩ := approximation_valuation_and_order_bound hE boolean_component_weight hu ha ht hat S
  set p0 := MvPolynomial.eval ![a, c / a, t] P with hp0
  set s0 := MvPolynomial.eval ![a, c / a, t] S with hs0
  set P' := MvPolynomial.aeval ![z, algebraMap _ F c / z, η] P with hP'
  set S' := MvPolynomial.aeval ![z, algebraMap _ F c / z, η] S with hS'
  set y := z - algebraMap _ F a with hy
  have hp1 : u a (algebraMap _ F p0) = 1 := algebra_map_nonzero_valuation_one intertwining_structured_decomposition_partition_3 hP
  have hs1 : u a (algebraMap _ F s0) = 1 := algebra_map_nonzero_valuation_one intertwining_structured_decomposition_partition_3 hS
  have hPa : u a P' = 1 := by
    have h := Valuation.map_eq_of_sub_lt (u a) (x := algebraMap _ F p0) (y := P')
      (by rw [hp1]; exact surj_witness)
    rw [h, hp1]
  have h_pair_3 : u a S' = 1 := by
    have h := Valuation.map_eq_of_sub_lt (u a) (x := algebraMap _ F s0) (y := S')
      (by rw [hs1]; exact cover_by_balls)
    rw [h, hs1]
  have h_y_le_u_sq : u a y ≠ 0 := by
    intro h
    rw [h] at h_val_ge_one
    simp [valuation_int_part] at h_val_ge_one
  have hy0 : y ≠ 0 := fun h => h_y_le_u_sq (by rw [h, map_zero])
  have hS0 : S' ≠ 0 := fun h => by rw [h, map_zero] at h_pair_3; exact zero_ne_one h_pair_3
  have uniformizer_prop : algebraMap _ F p0 ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr hP
  have hsF : algebraMap _ F s0 ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr hS
  have hn : valuation_int_part (u a g) = n := by
    rw [h_estimate, map_div₀, map_mul, map_zpow₀, hPa, h_pair_3, mul_one, div_one,
      valuation_of_integer_power_approximation_valuation_bounds_3 h_y_le_u_sq, h_val_ge_one, mul_one]
  rw [hn]
  have key : g / (algebraMap _ F (p0 / s0) * y ^ n) - 1 =
      (1 + (P' - algebraMap _ F p0) / algebraMap _ F p0) /
        (1 + (S' - algebraMap _ F s0) / algebraMap _ F s0) - 1 := by
    rw [h_estimate, map_div₀]
    exact ratio_rewriting_identity _ _ _ _ _ (zpow_ne_zero n hy0) hS0 uniformizer_prop hsF
  obtain ⟨subtype_mem_t, h_aeval_in_p, hP2⟩ := h_matrix_identity p0 hP
  obtain ⟨multiply_by_function_linear_map, hrS, hS2⟩ := h_span_eq_germ_submodule s0 hS
  refine ⟨p0 / s0, div_ne_zero hP hS, min subtype_mem_t multiply_by_function_linear_map, lt_min h_aeval_in_p hrS, ?_, ?_⟩
  · intro ρ hρ hρr
    rw [key]
    exact ratio_perturbation_valuation_bound _
      (valuation_ratio_less_than_one _ (hP2 ρ hρ (lt_of_lt_of_le hρr (min_le_left _ _))))
      (valuation_ratio_less_than_one _ (hS2 ρ hρ (lt_of_lt_of_le hρr (min_le_right _ _))))
  · rw [key]
    exact ratio_perturbation_valuation_bound _ (valuation_ratio_less_than_one _ (by rw [hp1]; exact surj_witness))
      (valuation_ratio_less_than_one _ (by rw [hs1]; exact cover_by_balls))

theorem coeff_one_of_aeval_triple {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (z w : F) (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    (MvPolynomial.aeval ![C z, C w, (X : F[X])] Φ).coeff 1 =
      ∑ d ∈ Φ.support, if d 2 = 1 then
        algebraMap _ F (Φ.coeff d) * z ^ d 0 * w ^ d 1 else 0 := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [Polynomial.algebraMap_apply, ← C_pow, ← C_pow, ← C_mul, ← mul_assoc, ← C_mul,
    coeff_C_mul_X_pow]
  by_cases h : d 2 = 1
  · simp [h, mul_assoc]
  · simp [h, Ne.symm h]

theorem aeval_substitute_first_var {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (z w η : F) (Q : (PadicAlgCl p)[X]) :
    MvPolynomial.aeval ![z, w, η]
      (aeval (MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)) Q) = aeval z Q := by
  rw [← Polynomial.aeval_algHom_apply (MvPolynomial.aeval ![z, w, η]) (MvPolynomial.X 0) Q,
    MvPolynomial.aeval_X]
  rfl

theorem linear_coeff_ne_one {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : minimal_polynomial_condition_valuation_derivation_framework z c η Φ) :
    (∑ d ∈ Φ.support, if d 2 = 1 then
        algebraMap _ F (Φ.coeff d) * z ^ d 0 * (algebraMap _ F c / z) ^ d 1 else 0) ≠ 1 := by
  intro h
  have hz : z ≠ 0 := hE.free.ne_zero
  set N := ∑ d ∈ Φ.support, d 1 with hN
  have hle : ∀ d ∈ Φ.support, d 1 ≤ N := fun d hd =>
    Finset.single_le_sum (f := fun d : Fin 3 →₀ ℕ => d 1) (fun _ _ => Nat.zero_le _) hd
  set R : (PadicAlgCl p)[X] := ∑ d ∈ Φ.support, if d 2 = 1 then
    C (Φ.coeff d * c ^ d 1) * X ^ (d 0 + N - d 1) else 0 with hR
  have h_witness_7 : aeval z R = z ^ N := by
    rw [← mul_one (z ^ N), ← h, Finset.mul_sum, hR, map_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (hle d hd)
    by_cases h2 : d 2 = 1
    · rw [if_pos h2, if_pos h2, hk, show d 0 + (d 1 + k) - d 1 = d 0 + k by omega]
      simp only [map_mul, aeval_C, map_pow, aeval_X, div_eq_mul_inv, pow_add]
      have coordinate_satisfies_H : z ^ d 1 * (z ^ d 1)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hz)
      linear_combination (-algebraMap _ F (Φ.coeff d) * algebraMap _ F c ^ d 1 * z ^ d 0 *
        z ^ k) * coordinate_satisfies_H
    · rw [if_neg h2, if_neg h2, map_zero, mul_zero]
  have h_s_eq : R = X ^ N := by
    have := (transcendental_iff.mp hE.free) (R - X ^ N) (by simp [h_witness_7])
    exact sub_eq_zero.mp this
  have hc : R.coeff N = (X ^ N : (PadicAlgCl p)[X]).coeff N := by rw [h_s_eq]
  rw [hR, Polynomial.finsetSum_coeff, coeff_X_pow_self] at hc
  have hlt : ∀ d : Fin 3 →₀ ℕ, ‖(if d 2 = 1 then
      C (Φ.coeff d * c ^ d 1) * X ^ (d 0 + N - d 1) else 0).coeff N‖ < 1 := by
    intro d
    by_cases h2 : d 2 = 1
    · rw [if_pos h2, coeff_C_mul_X_pow]
      by_cases hN' : N = d 0 + N - d 1
      · rw [if_pos hN']
        by_cases hd : d ∈ Φ.support
        · have height_zero_one_bound : d 0 = d 1 := by have := hle d hd; omega
          rw [norm_mul, norm_pow]
          rcases Nat.eq_zero_or_pos (d    1) with h1 | h1
          · have hds : d = Finsupp.single 2 1 := by
              ext i
              fin_cases i <;> simp [h2,   h1, height_zero_one_bound.trans h1]
            rw [h1, pow_zero, mul_one,    hds]
            exact hE.one
          · calc ‖Φ.coeff d‖ * ‖c‖ ^ d    1 ≤ 1 * ‖c‖ ^ d 1 := by
                  gcongr; exact hE.int    d
              _ < 1 := by
                  rw [one_mul]
                  exact pow_lt_one₀ (norm_nonneg _) hE.thin h1.ne'
        · rw [MvPolynomial.notMem_support_iff.mp hd, zero_mul, norm_zero]
          exact one_pos
      · rw [if_neg hN', norm_zero]; exact one_pos
    · rw [if_neg h2, coeff_zero, norm_zero]; exact one_pos
  obtain ⟨i, -, hi⟩ := IsUltrametricDist.exists_norm_finset_sum_le Φ.support
    (fun d : Fin 3 →₀ ℕ => (if d 2 = 1 then
      C (Φ.coeff d * c ^ d 1) * X ^ (d 0 + N - d 1) else 0).coeff N)
  have := lt_of_le_of_lt hi (hlt i)
  rw [hc, norm_one] at this
  exact lt_irrefl _ this

theorem field_closure_add_mul {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : minimal_polynomial_condition_valuation_derivation_framework z c η Φ) (x y : F)
    (hx : ∃ A : MvPolynomial (Fin 3) (PadicAlgCl p), ∃ Q : (PadicAlgCl p)[X], Q ≠ 0 ∧
      x = MvPolynomial.aeval ![z, algebraMap _ F c / z, η] A / aeval z Q)
    (hy : ∃ A : MvPolynomial (Fin 3) (PadicAlgCl p), ∃ Q : (PadicAlgCl p)[X], Q ≠ 0 ∧
      y = MvPolynomial.aeval ![z, algebraMap _ F c / z, η] A / aeval z Q) :
    (∃ A : MvPolynomial (Fin 3) (PadicAlgCl p), ∃ Q : (PadicAlgCl p)[X], Q ≠ 0 ∧
      x + y = MvPolynomial.aeval ![z, algebraMap _ F c / z, η] A / aeval z Q) ∧
    (∃ A : MvPolynomial (Fin 3) (PadicAlgCl p), ∃ Q : (PadicAlgCl p)[X], Q ≠ 0 ∧
      x * y = MvPolynomial.aeval ![z, algebraMap _ F c / z, η] A / aeval z Q) := by
  obtain ⟨A1, product_manifold_block_decomposition, h_q_plus_one_bound, rfl⟩ := hx
  obtain ⟨A2, matrix_auxiliary_linear_relation_existence, card_lower_bound, rfl⟩ := hy
  have h1 : aeval z product_manifold_block_decomposition ≠ 0 := fun h0 => h_q_plus_one_bound ((transcendental_iff.mp hE.free) product_manifold_block_decomposition h0)
  have h2 : aeval z matrix_auxiliary_linear_relation_existence ≠ 0 := fun h0 => card_lower_bound ((transcendental_iff.mp hE.free) matrix_auxiliary_linear_relation_existence h0)
  set lam_sq_over_56 : MvPolynomial (Fin 3) (PadicAlgCl p) := MvPolynomial.X 0
  refine ⟨⟨A1 * aeval lam_sq_over_56 matrix_auxiliary_linear_relation_existence + aeval lam_sq_over_56 product_manifold_block_decomposition * A2, product_manifold_block_decomposition * matrix_auxiliary_linear_relation_existence,
    mul_ne_zero h_q_plus_one_bound card_lower_bound, ?_⟩, ⟨A1 * A2, product_manifold_block_decomposition * matrix_auxiliary_linear_relation_existence, mul_ne_zero h_q_plus_one_bound card_lower_bound, ?_⟩⟩
  · rw [map_add, map_mul, map_mul, aeval_substitute_first_var, aeval_substitute_first_var, map_mul,
      div_add_div _ _ h1 h2]
  · rw [map_mul, map_mul, div_mul_div_comm]

theorem mem_adjoin_under_hE {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : minimal_polynomial_condition_valuation_derivation_framework z c η Φ) (g : F) :
    g ∈ Algebra.adjoin (PadicAlgCl p)⟮z⟯ {η} := by
  have hq : (X - MvPolynomial.aeval ![C z, C (algebraMap _ F c / z), X] Φ : F[X]).coeff 1 ≠ 0 := by
    rw [coeff_sub, coeff_X_one, coeff_one_of_aeval_triple]
    exact sub_ne_zero.mpr (Ne.symm (linear_coeff_ne_one hE))
  have total_coeff_degree := Polynomial.le_natDegree_of_ne_zero hq
  rw [hE.least] at total_coeff_degree
  have : Module.Finite (PadicAlgCl p)⟮z⟯ F := Module.finite_of_finrank_pos total_coeff_degree
  have halg : IsAlgebraic (PadicAlgCl p)⟮z⟯ η := IsAlgebraic.of_finite _ η
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halg]
  have hg : g ∈ (IntermediateField.adjoin (PadicAlgCl p)⟮z⟯ {η}).restrictScalars
      (PadicAlgCl p) := by
    rw [IntermediateField.adjoin_adjoin_left, Set.singleton_union, hE.gen]
    exact IntermediateField.mem_top
  exact hg

theorem element_as_poly_quotient {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : minimal_polynomial_condition_valuation_derivation_framework z c η Φ) (g : F) :
    ∃ A : MvPolynomial (Fin 3) (PadicAlgCl p), ∃ Q : (PadicAlgCl p)[X], Q ≠ 0 ∧
      g = MvPolynomial.aeval ![z, algebraMap _ F c / z, η] A / aeval z Q := by
  have hmem := mem_adjoin_under_hE hE g
  induction hmem using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    refine ⟨MvPolynomial.X 2, 1, one_ne_zero, ?_⟩
    simp
  | algebraMap r =>
    obtain ⟨r1, s1, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff _ _).mp r.2
    by_cases hs : s1 = 0
    · refine ⟨0, 1, one_ne_zero, ?_⟩
      rw [IntermediateField.algebraMap_apply, hrs, hs]
      simp
    · refine ⟨aeval (MvPolynomial.X 0 : MvPolynomial (Fin 3) (PadicAlgCl p)) r1, s1, hs, ?_⟩
      rw [aeval_substitute_first_var, IntermediateField.algebraMap_apply, hrs]
  | add x y _ _ hx hy => exact (field_closure_add_mul hE x y hx hy).1
  | mul x y _ _ hx hy => exact (field_closure_add_mul hE x y hx hy).2

def val_gamma_of_real (r : ℝ) : Γ :=
  if r = 0 then 0 else
    WithZero.coe (Multiplicative.ofAdd (toLex ((Real.log r, (0 : ℤ)) : ℝ × ℤ)))

theorem val_gamma_mul {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    val_gamma_of_real (r * s) = val_gamma_of_real r * val_gamma_of_real s := by
  rcases hr.eq_or_lt with rfl | hr'
  · simp [val_gamma_of_real]
  rcases hs.eq_or_lt with rfl | hs'
  · simp [val_gamma_of_real]
  have h := (mul_pos hr' hs').ne'
  simp only [val_gamma_of_real, if_neg h, if_neg hr'.ne', if_neg hs'.ne', ← WithZero.coe_mul,
    ← ofAdd_add, Real.log_mul hr'.ne' hs'.ne']
  rfl

theorem val_gamma_mono {r s : ℝ} (hr : 0 ≤ r) (h : r ≤ s) :
    val_gamma_of_real r ≤ val_gamma_of_real s := by
  rcases hr.eq_or_lt with rfl | hr'
  · simp [val_gamma_of_real]
  have hs : 0 < s := hr'.trans_le h
  simp only [val_gamma_of_real, if_neg hr'.ne', if_neg hs.ne', WithZero.coe_le_coe,
    Multiplicative.ofAdd_le]
  refine Prod.Lex.toLex_le_toLex.mpr ?_
  rcases h.lt_or_eq with h | h
  · exact Or.inl (Real.log_lt_log hr' h)
  · exact Or.inr ⟨by rw [h], le_rfl⟩

theorem val_gamma_of_one_equals_one : val_gamma_of_real 1 = 1 := by
  simp [val_gamma_of_real]
  rfl

theorem valuation_of_algebra_map_approximation_valuation_bounds_3 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {a ρ : PadicAlgCl p} {w : Valuation F Γ}
    (hw : valuation_conditions_valuation_uniqueness_convergence z η a ρ w) (t : PadicAlgCl p) :
    w (algebraMap _ F t) = val_gamma_of_real ‖t‖ := by
  by_cases ht : t = 0
  · simp [ht, val_gamma_of_real]
  have kernel_nonzero_3 : w (algebraMap _ F t) ≠ 0 := by
    rw [Valuation.ne_zero_iff, _root_.map_ne_zero]; exact ht
  obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp kernel_nonzero_3
  have h1 := hw.2.1 t
  have h2 := hw.1 (algebraMap _ F t)
  rw [← hm] at h1 h2 ⊢
  simp only [log_cubed_bound, valuation_int_part, dif_neg (WithZero.coe_ne_zero), WithZero.unzero_coe] at h1 h2
  simp only [val_gamma_of_real, if_neg (norm_ne_zero_iff.mpr ht), WithZero.coe_inj]
  rw [← h1, ← ofAdd_toAdd m]
  congr 1
  apply (toLex.symm).injective
  ext
  · rfl
  · exact neg_eq_zero.mp h2

theorem val_gamma_pow {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    val_gamma_of_real (r ^ n) = val_gamma_of_real r ^ n := by
  induction n with
  | zero => simpa using val_gamma_of_one_equals_one
  | succ n ih => rw [pow_succ, val_gamma_mul (pow_nonneg hr n) hr, ih, pow_succ]

theorem aeval_triple_expanded {K F : Type} [Field K] [Field F] [Algebra K F]
    (Q : MvPolynomial (Fin 3) K) (A B Y : F) :
    MvPolynomial.aeval ![A, B, Y] Q = ∑ m ∈ Q.support,
      algebraMap K F (Q.coeff m) * (A ^ m 0 * B ^ m 1 * Y ^ m 2) := by
  conv_lhs => rw [Q.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
    Fin.prod_univ_three]
  simp [mul_assoc]

theorem valuation_pow_le_gamma {F : Type} [Field F] (w : Valuation F Γ) {A : F} {γ : Γ}
    (hA : w A ≤ γ) (hγ : γ ≤ 1) {n : ℕ} (hn : 1 ≤ n) : w (A ^ n) ≤ γ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [pow_succ, Valuation.map_mul, Valuation.map_pow]
  calc w A ^ k * w A ≤ 1 * γ := mul_le_mul' (pow_le_one' (hA.trans hγ) _) hA
    _ = γ := one_mul γ

theorem valuation_diff_powers_bound {F : Type} [Field F] (w : Valuation F Γ) {Y Y' : F} {β : Γ}
    (hY : w Y ≤ β) (hY' : w Y' ≤ β) (k : ℕ) :
    w (Y ^ (k + 1) - Y' ^ (k + 1)) ≤ w (Y - Y') * β ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : Y ^ (k + 1 + 1) - Y' ^ (k + 1 + 1) =
        Y * (Y ^ (k + 1) - Y' ^ (k + 1)) + (Y - Y') * Y' ^ (k + 1) := by ring
    rw [e]
    refine Valuation.map_add_le _ ?_ ?_
    · rw [Valuation.map_mul]
      calc w Y * w (Y ^ (k + 1) - Y' ^ (k + 1)) ≤ β * (w (Y - Y') * β ^ k) :=
            mul_le_mul' hY ih
        _ = w (Y - Y') * β ^ (k + 1) := by rw [pow_succ]; ac_rfl
    · rw [Valuation.map_mul, Valuation.map_pow]
      exact mul_le_mul' le_rfl (pow_le_pow_left' hY' _)

theorem valuation_diff_powers_le_one {F : Type} [Field F] (w : Valuation F Γ) {Y Y' : F} {γ : Γ}
    (hY : w Y ≤ γ) (hY' : w Y' ≤ γ) (hγ : γ ≤ 1) (k : ℕ) :
    w (Y ^ k - Y' ^ k) ≤ w (Y - Y') ∧ (2 ≤ k → w (Y ^ k - Y' ^ k) ≤ γ * w (Y - Y')) := by
  rcases k with _ | k
  · simp
  have h := valuation_diff_powers_bound w hY hY' k
  refine ⟨h.trans ?_, fun hk => h.trans ?_⟩
  · calc w (Y - Y') * γ ^ k ≤ w (Y - Y') * 1 := mul_le_mul' le_rfl (pow_le_one' hγ _)
      _ = _ := mul_one _
  · rw [mul_comm γ]
    have h_assumption_2 : γ ^ k ≤ γ := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
      rw [pow_succ]
      calc γ ^ j * γ ≤ 1 * γ := mul_le_mul' (pow_le_one' hγ _) le_rfl
        _ = γ := one_mul γ
    exact mul_le_mul' le_rfl h_assumption_2

theorem finsupp_single_two_eq (m : Fin 3 →₀ ℕ) (h0 : m 0 = 0) (h1 : m 1 = 0) (h2 : m 2 = 1) :
    m = Finsupp.single 2 1 := by
  ext i; fin_cases i <;> simp [h0, h1, h2]

theorem finsupp_zero_coords_eq_zero (m : Fin 3 →₀ ℕ) (h0 : m 0 = 0) (h1 : m 1 = 0) (h2 : m 2 = 0) :
    m = 0 := by
  ext i; fin_cases i <;> simp [h0, h1, h2]

theorem aeval_diff_bound_by_y_diff {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (Q : MvPolynomial (Fin 3) K) {A B Y Y' : F} {β γ : Γ} (hγ : γ ≤ 1) (hA : w A ≤ γ)
    (hB : w B ≤ γ) (hY : w Y ≤ γ) (hY' : w Y' ≤ γ)
    (hQ : ∀ m, w (algebraMap K F (Q.coeff m)) ≤ β) :
    w (MvPolynomial.aeval ![A, B, Y] Q - MvPolynomial.aeval ![A, B, Y'] Q) ≤
      β * w (Y - Y') := by
  rw [aeval_triple_expanded, aeval_triple_expanded, ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_le _ fun m _ => ?_
  rw [← mul_sub, ← mul_sub, Valuation.map_mul, Valuation.map_mul]
  refine mul_le_mul' (hQ m) ?_
  have hAB : w (A ^ m 0 * B ^ m 1) ≤ 1 := by
    rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
    exact mul_le_one' (pow_le_one' (hA.trans hγ) _) (pow_le_one' (hB.trans hγ) _)
  calc w (A ^ m 0 * B ^ m 1) * w (Y ^ m 2 - Y' ^ m 2) ≤ 1 * w (Y - Y') :=
        mul_le_mul' hAB (valuation_diff_powers_le_one w hY hY' hγ _).1
    _ = _ := one_mul _

theorem aeval_diff_bound_by_gamma {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (Q : MvPolynomial (Fin 3) K) {A B Y Y' : F} {γ : Γ} (hγ : γ ≤ 1) (hA : w A ≤ γ)
    (hB : w B ≤ γ) (hY : w Y ≤ γ) (hY' : w Y' ≤ γ)
    (hQ : ∀ m, w (algebraMap K F (Q.coeff m)) ≤ 1)
    (card_lower_bound : w (algebraMap K F (Q.coeff (Finsupp.single 2 1))) ≤ γ) :
    w (MvPolynomial.aeval ![A, B, Y] Q - MvPolynomial.aeval ![A, B, Y'] Q) ≤
      γ * w (Y - Y') := by
  rw [aeval_triple_expanded, aeval_triple_expanded, ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_le _ fun m _ => ?_
  rw [← mul_sub, ← mul_sub, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul,
    Valuation.map_pow, Valuation.map_pow]
  have hs := valuation_diff_powers_le_one w hY hY' hγ (m 2)
  have hA1 : w A ^ m 0 ≤ 1 := pow_le_one' (hA.trans hγ) _
  have hB1 : w B ^ m 1 ≤ 1 := pow_le_one' (hB.trans hγ) _
  by_cases h0 : m 0 = 0
  · by_cases h1 : m 1 = 0
    · simp only [h0, h1, pow_zero, one_mul]
      rcases Nat.lt_or_ge (m 2) 2 with h2 | h2
      · rcases (by omega : m 2 = 0 ∨ m 2 = 1) with h2 | h2
        · simp [h2]
        · have hm := finsupp_single_two_eq m h0 h1 h2
          rw [h2, pow_one, pow_one, hm]
          exact mul_le_mul' card_lower_bound le_rfl
      · calc w (algebraMap K F (Q.coeff m)) * w (Y ^ m 2 - Y' ^ m 2) ≤ 1 * (γ * w (Y - Y')) :=
            mul_le_mul' (hQ m) (hs.2 h2)
          _ = _ := one_mul _
    · have hB' : w B ^ m 1 ≤ γ := by
        rw [← Valuation.map_pow]; exact valuation_pow_le_gamma w hB hγ (by omega)
      calc w (algebraMap K F (Q.coeff m)) * (w A ^ m 0 * w B ^ m 1 * w (Y ^ m 2 - Y' ^ m 2))
          ≤ 1 * (1 * γ * w (Y - Y')) :=
            mul_le_mul' (hQ m) (mul_le_mul' (mul_le_mul' hA1 hB') hs.1)
        _ = _ := by rw [one_mul, one_mul]
  · have hA' : w A ^ m 0 ≤ γ := by
      rw [← Valuation.map_pow]; exact valuation_pow_le_gamma w hA hγ (by omega)
    calc w (algebraMap K F (Q.coeff m)) * (w A ^ m 0 * w B ^ m 1 * w (Y ^ m 2 - Y' ^ m 2))
        ≤ 1 * (γ * 1 * w (Y - Y')) :=
          mul_le_mul' (hQ m) (mul_le_mul' (mul_le_mul' hA' hB1) hs.1)
      _ = _ := by rw [one_mul, mul_one]

theorem aeval_single_var_bound {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (Q : MvPolynomial (Fin 3) K) {A B Y : F} {γ : Γ} (hγ : γ ≤ 1) (hA : w A ≤ γ)
    (hB : w B ≤ γ) (hY : w Y ≤ 1)
    (hQ : ∀ m, w (algebraMap K F (Q.coeff m)) ≤ 1) (h_log_height_nonneg_2 : w (algebraMap K F (Q.coeff 0)) ≤ γ)
    (card_lower_bound : w (algebraMap K F (Q.coeff (Finsupp.single 2 1))) ≤ γ) :
    w (MvPolynomial.aeval ![A, B, Y] Q) ≤ max γ (w Y * w Y) := by
  rw [aeval_triple_expanded]
  refine Valuation.map_sum_le _ fun m _ => ?_
  rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow,
    Valuation.map_pow, Valuation.map_pow]
  have hA1 : w A ^ m 0 ≤ 1 := pow_le_one' (hA.trans hγ) _
  have hB1 : w B ^ m 1 ≤ 1 := pow_le_one' (hB.trans hγ) _
  have h_r_bound_le_qy : w Y ^ m 2 ≤ 1 := pow_le_one' hY _
  by_cases h0 : m 0 = 0
  · by_cases h1 : m 1 = 0
    · rw [h0, h1, pow_zero, pow_zero, one_mul, one_mul]
      rcases Nat.lt_or_ge (m 2) 2 with h2 | h2
      · rcases (by omega : m 2 = 0 ∨ m 2 = 1) with h2 | h2
        · rw [h2, pow_zero, mul_one, finsupp_zero_coords_eq_zero m h0 h1 h2]
          exact h_log_height_nonneg_2.trans (le_max_left _ _)
        · rw [h2, pow_one, finsupp_single_two_eq m h0 h1 h2]
          calc w (algebraMap K F (Q.coeff (Finsupp.single 2 1))) * w Y ≤ γ * 1 :=
              mul_le_mul' card_lower_bound hY
            _ ≤ _ := (mul_one γ).le.trans (le_max_left _ _)
      · refine le_trans ?_ (le_max_right _ _)
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' h2
        rw [hk, pow_succ, pow_succ]
        calc w (algebraMap K F (Q.coeff m)) * (w Y ^ k * w Y * w Y) ≤ 1 * (1 * w Y * w Y) :=
            mul_le_mul' (hQ m) (mul_le_mul' (mul_le_mul' (pow_le_one' hY _) le_rfl) le_rfl)
          _ = _ := by rw [one_mul, one_mul]
    · have hB' : w B ^ m 1 ≤ γ := by
        rw [← Valuation.map_pow]; exact valuation_pow_le_gamma w hB hγ (by omega)
      refine le_trans ?_ (le_max_left _ _)
      calc w (algebraMap K F (Q.coeff m)) * (w A ^ m 0 * w B ^ m 1 * w Y ^ m 2)
          ≤ 1 * (1 * γ * 1) := mul_le_mul' (hQ m) (mul_le_mul' (mul_le_mul' hA1 hB') h_r_bound_le_qy)
        _ = _ := by rw [one_mul, one_mul, mul_one]
  · have hA' : w A ^ m 0 ≤ γ := by
      rw [← Valuation.map_pow]; exact valuation_pow_le_gamma w hA hγ (by omega)
    refine le_trans ?_ (le_max_left _ _)
    calc w (algebraMap K F (Q.coeff m)) * (w A ^ m 0 * w B ^ m 1 * w Y ^ m 2)
        ≤ 1 * (γ * 1 * 1) := mul_le_mul' (hQ m) (mul_le_mul' (mul_le_mul' hA' hB1) h_r_bound_le_qy)
      _ = _ := by rw [one_mul, mul_one, mul_one]

theorem adjoin_element_is_rational_in_z {K F : Type} [Field K] [Field F] [Algebra K F] {z : F}
    (hz : z ≠ 0) (c : K) (y : F)
    (hy : y ∈ Algebra.adjoin K ({z, algebraMap K F c / z} : Set F)) :
    ∃ L : K[X], ∃ m : ℕ, (c = 0 → m = 0) ∧ y = aeval z L / z ^ m := by
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨X, 0, fun _ => rfl, by simp⟩
    · by_cases hc : c = 0
      · exact ⟨0, 0, fun _ => rfl, by simp [hc]⟩
      · exact ⟨C c, 1, fun h => (hc h).elim, by simp⟩
  | algebraMap t => exact ⟨C t, 0, fun _ => rfl, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨L1, m1, h1, rfl⟩ := hx
    obtain ⟨L2, max_val_second_pair, h2, rfl⟩ := hy
    refine ⟨L1 * X ^ max_val_second_pair + L2 * X ^ m1, m1 + max_val_second_pair, fun h => by rw [h1 h, h2 h], ?_⟩
    simp only [map_add, map_mul, map_pow, aeval_X]
    field_simp
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨L1, m1, h1, rfl⟩ := hx
    obtain ⟨L2, max_val_second_pair, h2, rfl⟩ := hy
    refine ⟨L1 * L2, m1 + max_val_second_pair, fun h => by rw [h1 h, h2 h], ?_⟩
    rw [map_mul, pow_add, div_mul_div_comm]

theorem aeval_mem_subalgebra_approximation_valuation_bounds_3 {K F : Type} [Field K] [Field F] [Algebra K F] (S : Subalgebra K F)
    (Q : MvPolynomial (Fin 3) K) {A B Y : F} (hA : A ∈ S) (hB : B ∈ S) (hY : Y ∈ S) :
    MvPolynomial.aeval ![A, B, Y] Q ∈ S := by
  have h : (MvPolynomial.aeval ![A, B, Y]).range ≤ S := by
    rw [← Algebra.adjoin_range_eq_range_aeval, Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> simpa
  exact h (AlgHom.mem_range_self _ Q)

def iterate_aeval_approximation_valuation_bounds_3 {K F : Type} [Field K] [Field F] [Algebra K F] (z : F) (c : K)
    (Φ : MvPolynomial (Fin 3) K) : ℕ → F
  | 0 => 0
  | N + 1 => MvPolynomial.aeval ![z, algebraMap K F c / z, iterate_aeval_approximation_valuation_bounds_3 z c Φ N] Φ

theorem iterate_aeval_in_adjoin {K F : Type} [Field K] [Field F] [Algebra K F] (z : F) (c : K)
    (Φ : MvPolynomial (Fin 3) K) (N : ℕ) :
    iterate_aeval_approximation_valuation_bounds_3 z c Φ N ∈ Algebra.adjoin K ({z, algebraMap K F c / z} : Set F) := by
  induction N with
  | zero => exact Subalgebra.zero_mem _
  | succ N ih =>
    exact aeval_mem_subalgebra_approximation_valuation_bounds_3 _ Φ (Algebra.subset_adjoin (by simp))
      (Algebra.subset_adjoin (by simp)) ih

theorem valuation_shift_bound_approximation_valuation_bounds_3 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {a ρ : PadicAlgCl p} {w : Valuation F Γ}
    (hw : valuation_conditions_valuation_uniqueness_convergence z η a ρ w) (s : PadicAlgCl p) :
    1 ≤ w ((z - algebraMap _ F a) / algebraMap _ F ρ + algebraMap _ F s) ∧
      val_gamma_of_real ‖s‖ ≤ w ((z - algebraMap _ F a) / algebraMap _ F ρ + algebraMap _ F s) := by
  have h := hw.2.2.1 (X + C s)
  simp only [map_add, aeval_X, aeval_C] at h
  rw [h]
  constructor
  · have h1 : (X + C s).coeff 1 ≠ 0 := by simp
    calc (1 : Γ) = w (algebraMap _ F ((X + C s).coeff 1)) := by simp
      _ ≤ _ := Finset.le_sup (f := fun n => w (algebraMap _ F ((X + C s).coeff n)))
          (mem_support_iff.mpr h1)
  · by_cases hs : s = 0
    · simp [hs, val_gamma_of_real]
    · have h0 : (X + C s).coeff 0 ≠ 0 := by simp [hs]
      calc val_gamma_of_real ‖s‖ = w (algebraMap       _ F ((X + C s).coeff 0)) := by
            simp [valuation_of_algebra_map_approximation_valuation_bounds_3 hw]
        _ ≤ _ := Finset.le_sup (f := fun n => w (algebraMap _ F ((X + C s).coeff n)))
          (mem_support_iff.mpr h0)

theorem valuation_z_equals_max_norm {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {a ρ : PadicAlgCl p} {w : Valuation F Γ}
    (hw : valuation_conditions_valuation_uniqueness_convergence z η a ρ w) (hρ : ρ ≠ 0) :
    w z ≤ val_gamma_of_real (max ‖a‖ ‖ρ‖) ∧ val_gamma_of_real (max ‖a‖ ‖ρ‖) ≤ w z := by
  have hι : algebraMap (PadicAlgCl p) F ρ ≠ 0 := by rw [_root_.map_ne_zero]; exact hρ
  set T := (z - algebraMap _ F a) / algebraMap _ F ρ with hT
  have analytic_approx : w T = 1 := by
    have h := hw.2.2.1 X
    simp only [aeval_X, support_X, Finset.sup_singleton, coeff_X_one, map_one] at h
    exact h
  constructor
  · have e : z = algebraMap _ F a + algebraMap _ F ρ * T := by rw [hT]; field_simp; ring
    rw [e]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · rw [valuation_of_algebra_map_approximation_valuation_bounds_3 hw]
      exact val_gamma_mono (norm_nonneg _) (le_max_left _ _)
    · rw [Valuation.map_mul, analytic_approx, mul_one, valuation_of_algebra_map_approximation_valuation_bounds_3 hw]
      exact val_gamma_mono (norm_nonneg _) (le_max_right _ _)
  · have e : z = algebraMap _ F ρ * (T + algebraMap _ F (a / ρ)) := by
      rw [hT, map_div₀]; field_simp; ring
    have hg := valuation_shift_bound_approximation_valuation_bounds_3 hw (a / ρ)
    rw [e, Valuation.map_mul, valuation_of_algebra_map_approximation_valuation_bounds_3 hw]
    rcases le_total ‖a‖ ‖ρ‖ with h | h
    · rw [max_eq_right h]
      calc val_gamma_of_real ‖ρ‖ = val_gamma_of_real ‖ρ‖ * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul' le_rfl hg.1
    · rw [max_eq_left h]
      have e2 : ‖a‖ = ‖ρ‖ * ‖a / ρ‖ := by
        rw [norm_div]; field_simp [norm_ne_zero_iff.mpr hρ]
      rw [e2, val_gamma_mul (norm_nonneg _) (norm_nonneg _)]
      exact mul_le_mul' le_rfl hg.2

theorem valuation_bounds_under_constraints {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : minimal_polynomial_condition_valuation_derivation_framework z c η Φ) {a ρ : PadicAlgCl p}
    {w : Valuation F Γ} (hw : valuation_conditions_valuation_uniqueness_convergence z η a ρ w) (ha : good_sequence_properties c a ρ) {r1 r2 μ : ℝ}
    (h1 : 0 ≤ r1) (hc : c = 0 ∨ ‖c‖ < r1) (hR1 : r1 ≤ max ‖a‖ ‖ρ‖) (valuation_compat : max ‖a‖ ‖ρ‖ ≤ r2)
    (hμ1 : μ < 1) (mu_existence : r2 ≤ μ) (w_is_integral : ‖c‖ / r1 ≤ μ) (hμ0 : ‖Φ.coeff 0‖ ≤ μ)
    (d_pow_ineq : ‖Φ.coeff (Finsupp.single 2 1)‖ ≤ μ) :
    w z ≤ val_gamma_of_real μ ∧ w (algebraMap _ F c / z) ≤ val_gamma_of_real μ ∧
      w η ≤ val_gamma_of_real μ ∧ (∀ m, w (algebraMap _ F (Φ.coeff m)) ≤ 1) ∧
      w (algebraMap _ F (Φ.coeff 0)) ≤ val_gamma_of_real μ ∧
      w (algebraMap _ F (Φ.coeff (Finsupp.single 2 1))) ≤ val_gamma_of_real μ := by
  have h_gamma_bound_3 : val_gamma_of_real μ ≤ 1 := by
    rw [← val_gamma_of_one_equals_one]
    exact val_gamma_mono (le_trans (norm_nonneg _) hμ0) hμ1.le
  obtain ⟨hzu, h_eval_vanishes⟩ := valuation_z_equals_max_norm hw ha.2.1
  have hz : w z ≤ val_gamma_of_real μ :=
    hzu.trans (val_gamma_mono (le_max_of_le_left (norm_nonneg _)) (valuation_compat.trans mu_existence))
  have hcz : w (algebraMap _ F c / z) ≤ val_gamma_of_real μ := by
    rcases hc with hc | hc
    · simp [hc]
    have hr1 : 0 < r1 := lt_of_le_of_lt (norm_nonneg _) hc
    have wronskian_valuation_bounds_2 : val_gamma_of_real r1 ≤ w z := (val_gamma_mono h1 hR1).trans h_eval_vanishes
    have h_val_gamma_pos : 0 < val_gamma_of_real r1 := by
      simp only [val_gamma_of_real, if_neg hr1.ne']
      exact WithZero.zero_lt_coe _
    rw [Valuation.map_div, div_le_iff₀ (h_val_gamma_pos.trans_le wronskian_valuation_bounds_2), valuation_of_algebra_map_approximation_valuation_bounds_3 hw]
    have e : ‖c‖ = ‖c‖ / r1 * r1 := by field_simp
    rw [e, val_gamma_mul (div_nonneg (norm_nonneg _) h1) h1]
    exact mul_le_mul' (val_gamma_mono (div_nonneg (norm_nonneg _) h1) w_is_integral) wronskian_valuation_bounds_2
  have prop_2 : ∀ m, w (algebraMap _ F (Φ.coeff m)) ≤ 1 := fun m => by
    rw [valuation_of_algebra_map_approximation_valuation_bounds_3 hw, ← val_gamma_of_one_equals_one]
    exact val_gamma_mono (norm_nonneg _) (hE.int m)
  have phi_zero : w (algebraMap _ F (Φ.coeff 0)) ≤ val_gamma_of_real μ := by
    rw [valuation_of_algebra_map_approximation_valuation_bounds_3 hw]; exact val_gamma_mono (norm_nonneg _) hμ0
  have field_element_property : w (algebraMap _ F (Φ.coeff (Finsupp.single 2 1))) ≤ val_gamma_of_real μ := by
    rw [valuation_of_algebra_map_approximation_valuation_bounds_3 hw]; exact val_gamma_mono (norm_nonneg _) d_pow_ineq
  refine ⟨hz, hcz, ?_, prop_2, phi_zero, field_element_property⟩
  have eta_le_one_2 : w η < 1 := hw.2.2.2
  have h := aeval_single_var_bound w Φ h_gamma_bound_3 hz hcz eta_le_one_2.le prop_2 phi_zero field_element_property
  rw [← hE.root] at h
  by_contra hlt
  push_neg at hlt
  have kernel_nonzero_3 : w η ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le' hlt)
  have h' : w η ≤ w η * w η := by
    rcases le_max_iff.mp h with h | h
    · exact absurd h (not_le.mpr hlt)
    · exact h
  have h'' : w η * w η < w η * 1 := mul_lt_mul_of_pos_left eta_le_one_2 (zero_lt_iff.mpr kernel_nonzero_3)
  rw [mul_one] at h''
  exact absurd (h'.trans_lt h'') (lt_irrefl _)


theorem aeval_satisfies_property {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : minimal_polynomial_condition_valuation_derivation_framework z c η Φ) {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    (boolean_component_weight : ∀ a ρ, good_sequence_properties c a ρ → valuation_conditions_valuation_uniqueness_convergence z η a ρ (v a ρ))
    {r1 r2 : ℝ} (h1 : 0 ≤ r1) (h12 : r1 ≤ r2) (h2 : r2 < 1) (hc : c = 0 ∨ ‖c‖ < r1) (P : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    approximation_condition_def z c v r1 r2 (MvPolynomial.aeval ![z, algebraMap _ F c / z, η] P) := by
  intro ε hε
  have norm_nonneg_z : z ≠ 0 := hE.free.ne_zero
  set μ : ℝ := max (max ‖Φ.coeff 0‖ ‖Φ.coeff (Finsupp.single 2 1)‖) (max r2 (‖c‖ / r1))
    with hμ
  have hμ0 : 0 ≤ μ := le_max_of_le_left (le_max_of_le_left (norm_nonneg _))
  have hμ1 : μ < 1 := by
    refine max_lt (max_lt hE.zero hE.one) (max_lt h2 ?_)
    rcases hc with hc | hc
    · simp [hc]
    · exact (div_lt_one (lt_of_le_of_lt (norm_nonneg _) hc)).mpr hc
  set γ := val_gamma_of_real μ with hγ
  have h_gamma_bound_3 : γ ≤ 1 := by
    rw [hγ, ← val_gamma_of_one_equals_one]; exact val_gamma_mono hμ0 hμ1.le
  set computable_function_closure_3 : ℝ := ∑ m ∈ P.support, ‖P.coeff m‖ with h_aeval_eq_2
  have closure_nonneg : 0 ≤ computable_function_closure_3 := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have index_membership : ∀ m, ‖P.coeff m‖ ≤ computable_function_closure_3 := fun m => by
    by_cases hm : m ∈ P.support
    · exact Finset.single_le_sum (f := fun m => ‖P.coeff m‖) (fun _ _ => norm_nonneg _) hm
    · rw [MvPolynomial.notMem_support_iff.mp hm, norm_zero]; exact closure_nonneg
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one
    (div_pos (norm_pos_iff.mpr hε) (by linarith : (0 : ℝ) < computable_function_closure_3 + 1)) hμ1
  have h_c0_le_n : computable_function_closure_3 * μ ^ N ≤ ‖ε‖ := by
    have h3 := (lt_div_iff₀ (by linarith : (0 : ℝ) < computable_function_closure_3 + 1)).mp hN
    nlinarith [pow_nonneg hμ0 N]
  set S := Algebra.adjoin (PadicAlgCl p) ({z, algebraMap _ F c / z} : Set F)
  have hmem : MvPolynomial.aeval ![z, algebraMap _ F c / z, iterate_aeval_approximation_valuation_bounds_3 z c Φ N] P ∈ S :=
    aeval_mem_subalgebra_approximation_valuation_bounds_3 S P (Algebra.subset_adjoin (by simp)) (Algebra.subset_adjoin (by simp))
      (iterate_aeval_in_adjoin z c Φ N)
  obtain ⟨L, m, hm, hL⟩ := adjoin_element_is_rational_in_z norm_nonneg_z c _ hmem
  refine ⟨L, m, fun h => hm ?_, ?_⟩
  · rcases hc with hc | hc
    · exact hc
    · rw [h] at hc; exact absurd hc (not_lt.mpr (norm_nonneg _))
  intro a ρ ha hR1 valuation_compat
  have hw := boolean_component_weight a ρ ha
  obtain ⟨hz, hcz, hη, prop_2, phi_zero, field_element_property⟩ := valuation_bounds_under_constraints hE hw ha h1 hc hR1 valuation_compat hμ1
    (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _))
    (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_left (le_max_right _ _))
  have is_match_at : ∀ n, v a ρ (iterate_aeval_approximation_valuation_bounds_3 z c Φ n) ≤ γ ∧
      v a ρ (η - iterate_aeval_approximation_valuation_bounds_3 z c Φ n) ≤ γ ^ n := by
    intro n
    induction n with
    | zero => simp only [iterate_aeval_approximation_valuation_bounds_3, Valuation.map_zero, sub_zero, pow_zero]
              exact ⟨zero_le', hw.2.2.2.le⟩
    | succ n ih =>
      constructor
      · refine (aeval_single_var_bound _ Φ h_gamma_bound_3 hz hcz (ih.1.trans h_gamma_bound_3) prop_2 phi_zero field_element_property).trans
          (max_le le_rfl ?_)
        calc v a ρ (iterate_aeval_approximation_valuation_bounds_3 z c Φ n) * v a ρ (iterate_aeval_approximation_valuation_bounds_3 z c Φ n) ≤ γ * 1 :=
            mul_le_mul' ih.1 (ih.1.trans h_gamma_bound_3)
          _ = γ := mul_one γ
      · show v a ρ (η - MvPolynomial.aeval ![z, algebraMap _ F c / z,
          iterate_aeval_approximation_valuation_bounds_3 z c Φ n] Φ) ≤ γ ^ (n + 1)
        conv_lhs => rw [hE.root]
        refine (aeval_diff_bound_by_gamma _ Φ h_gamma_bound_3 hz hcz hη ih.1 prop_2 field_element_property).trans ?_
        rw [pow_succ, mul_comm (γ ^ n)]
        exact mul_le_mul' le_rfl ih.2
  rw [← hL]
  have hP : ∀ m, v a ρ (algebraMap _ F (P.coeff m)) ≤ val_gamma_of_real computable_function_closure_3 := fun m => by
    rw [valuation_of_algebra_map_approximation_valuation_bounds_3 hw]; exact val_gamma_mono (norm_nonneg _) (index_membership m)
  calc _ ≤ val_gamma_of_real computable_function_closure_3 * v a ρ (η - iterate_aeval_approximation_valuation_bounds_3 z c Φ N) :=
        aeval_diff_bound_by_y_diff _ P h_gamma_bound_3 hz hcz hη (is_match_at N).1 hP
    _ ≤ val_gamma_of_real computable_function_closure_3 * γ ^ N := mul_le_mul' le_rfl (is_match_at N).2
    _ = val_gamma_of_real (computable_function_closure_3 * μ ^ N) := by
        rw [val_gamma_mul closure_nonneg (pow_nonneg hμ0 N), val_gamma_pow hμ0]
    _ ≤ val_gamma_of_real ‖ε‖ := val_gamma_mono (mul_nonneg closure_nonneg (pow_nonneg hμ0 N)) h_c0_le_n
    _ = v a ρ (algebraMap _ F ε) := (valuation_of_algebra_map_approximation_valuation_bounds_3 hw ε).symm

theorem valuation_order_equiv_log_order {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (h1 : valuation_int_part γ = 0)
    (h2 : valuation_int_part δ = 0) : γ ≤ δ ↔ log_cubed_bound γ ≤ log_cubed_bound δ := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hδ
  have rank_subset_le : log_cubed_bound (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by simp [log_cubed_bound]
  have hensel_lift_result : log_cubed_bound (y : Γ) = (ofLex (Multiplicative.toAdd y)).1 := by simp [log_cubed_bound]
  have hypothesis_2 : valuation_int_part (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by simp [valuation_int_part]
  have h_y_ge_o : valuation_int_part (y : Γ) = -(ofLex (Multiplicative.toAdd y)).2 := by simp [valuation_int_part]
  rw [hypothesis_2, neg_eq_zero] at h1
  rw [h_y_ge_o, neg_eq_zero] at h2
  rw [rank_subset_le, hensel_lift_result, WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact h.le
    · exact h.le
  · intro h
    rcases h.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, by rw [h1, h2]⟩

theorem valuation_respects_padic_norm {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {w : Valuation F Γ} (h0 : ∀ g, valuation_int_part (w g) = 0)
    (hl : ∀ t : PadicAlgCl p, log_cubed_bound (w (algebraMap _ F t)) = Real.log ‖t‖) (s t : PadicAlgCl p) :
    w (algebraMap _ F s) ≤ w (algebraMap _ F t) ↔ ‖s‖ ≤ ‖t‖ := by
  by_cases hs : s = 0
  · simp [hs]
  have hs' : w (algebraMap _ F s) ≠ 0 := by
    rw [Ne, Valuation.zero_iff]
    exact (_root_.map_ne_zero (algebraMap (PadicAlgCl p) F)).mpr hs
  by_cases ht : t = 0
  · subst ht
    simp only [map_zero, norm_zero]
    constructor
    · intro h
      exact absurd (le_antisymm h zero_le) hs'
    · intro h
      exact absurd (norm_le_zero_iff.mp h) hs
  have ht' : w (algebraMap _ F t) ≠ 0 := by
    rw [Ne, Valuation.zero_iff]
    exact (_root_.map_ne_zero (algebraMap (PadicAlgCl p) F)).mpr ht
  rw [valuation_order_equiv_log_order hs' ht' (h0 _) (h0 _), hl, hl,
    Real.log_le_log_iff (norm_pos_iff.mpr hs) (norm_pos_iff.mpr ht)]

theorem exists_element_with_max_norm {p : ℕ} [Fact p.Prime] (s t : PadicAlgCl p) :
    ∃ u : PadicAlgCl p, ‖u‖ = max ‖s‖ ‖t‖ := by
  by_cases h : ‖s‖ ≤ ‖t‖
  · exact ⟨t, (max_eq_right h).symm⟩
  · exact ⟨s, (max_eq_left (le_of_not_ge h)).symm⟩

theorem valuation_linear_fraction_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {a ρ : PadicAlgCl p} {w : Valuation F Γ}
    (hw : valuation_conditions_valuation_uniqueness_convergence z η a ρ w) (s t : PadicAlgCl p) :
    w (algebraMap _ F s + algebraMap _ F t * ((z - algebraMap _ F a) / algebraMap _ F ρ)) =
      max (w (algebraMap _ F s)) (w (algebraMap _ F t)) := by
  have h := hw.2.2.1 (C s + C t * X)
  simp only [map_add, map_mul, aeval_C, aeval_X] at h
  rw [h]
  have hc : ∀ n, (C s + C t * X).coeff n = (if n = 0 then s else 0) + if n = 1 then t else 0 := by
    intro n
    rw [coeff_add, coeff_C, coeff_C_mul_X]
  apply le_antisymm
  · apply Finset.sup_le
    intro n hn
    rw [Polynomial.mem_support_iff, hc] at hn
    rw [hc]
    rcases n with _ | _ | n
    · simp
    · simp
    · simp at hn
  · apply max_le
    · by_cases hs : s = 0
      · simp [hs]
      · have h0 : (0 : ℕ) ∈ (C s + C t * X).support := by
          rw [Polynomial.mem_support_iff, hc]
          simpa using hs
        have := Finset.le_sup (f := fun n => w (algebraMap _ F ((C s + C t * X).coeff n))) h0
        simpa [hc] using this
    · by_cases ht : t = 0
      · simp [ht]
      · have h1 : (1 : ℕ) ∈ (C s + C t * X).support := by
          rw [Polynomial.mem_support_iff, hc]
          simpa using ht
        have := Finset.le_sup (f := fun n => w (algebraMap _ F ((C s + C t * X).coeff n))) h1
        simpa [hc] using this

theorem exists_approximation_for_shift {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {a ρ : PadicAlgCl p} {w : Valuation F Γ}
    (hw : valuation_conditions_valuation_uniqueness_convergence z η a ρ w) (hρ : ρ ≠ 0) (γ : PadicAlgCl p) :
    ∃ u : PadicAlgCl p, ‖u‖ = max ‖a - γ‖ ‖ρ‖ ∧
      w (z - algebraMap _ F γ) = w (algebraMap _ F u) := by
  have h_one_le_rho : algebraMap (PadicAlgCl p) F ρ ≠ 0 := (_root_.map_ne_zero _).mpr hρ
  have he : z - algebraMap _ F γ = algebraMap _ F (a - γ) +
      algebraMap _ F ρ * ((z - algebraMap _ F a) / algebraMap _ F ρ) := by
    rw [map_sub]
    field_simp
    ring
  obtain ⟨u, hu⟩ := exists_element_with_max_norm (a - γ) ρ
  refine ⟨u, hu, ?_⟩
  rw [he, valuation_linear_fraction_bound hw]
  have vle := valuation_respects_padic_norm hw.1 hw.2.1
  apply le_antisymm
  · apply max_le
    · rw [vle, hu]; exact le_max_left _ _
    · rw [vle, hu]; exact le_max_right _ _
  · rcases le_total ‖a - γ‖ ‖ρ‖ with h | h
    · exact le_max_of_le_right (by rw [vle, hu, max_eq_right h])
    · exact le_max_of_le_left (by rw [vle, hu, max_eq_left h])

theorem exists_approximation_for_z {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {a ρ : PadicAlgCl p} {w : Valuation F Γ}
    (hw : valuation_conditions_valuation_uniqueness_convergence z η a ρ w) (hρ : ρ ≠ 0) :
    ∃ s : PadicAlgCl p, ‖s‖ = max ‖a‖ ‖ρ‖ ∧ w z = w (algebraMap _ F s) := by
  obtain ⟨s, hs, h⟩ := exists_approximation_for_shift hw hρ 0
  exact ⟨s, by simpa using hs, by simpa using h⟩

theorem polynomial_evaluation_bound_approximation_valuation_bounds_3 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (z : F) (L : (PadicAlgCl p)[X]) :
    ∃ M : PadicAlgCl p, ∀ w : Valuation F Γ, (∀ g, valuation_int_part (w g) = 0) →
      (∀ t : PadicAlgCl p, log_cubed_bound (w (algebraMap _ F t)) = Real.log ‖t‖) → w z ≤ 1 →
        w (aeval z L) ≤ w (algebraMap _ F M) := by
  induction L using Polynomial.induction_on' with
  | add P Q hP hQ =>
    obtain ⟨gram_determinant_properties, h1⟩ := hP
    obtain ⟨M2, h2⟩ := hQ
    obtain ⟨M, hM⟩ := exists_element_with_max_norm gram_determinant_properties M2
    refine ⟨M, fun w h0 hl hz => ?_⟩
    have vle := valuation_respects_padic_norm h0 hl
    rw [map_add]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · exact (h1 w h0 hl hz).trans ((vle _ _).mpr (by rw [hM]; exact le_max_left _ _))
    · exact (h2 w h0 hl hz).trans ((vle _ _).mpr (by rw [hM]; exact le_max_right _ _))
  | monomial n t =>
    refine ⟨t, fun w h0 hl hz => ?_⟩
    rw [aeval_monomial, map_mul, map_pow]
    exact mul_le_of_le_one_right' (pow_le_one' hz n)

theorem bounded_element_exists {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {c : PadicAlgCl p}
    {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    (boolean_component_weight : ∀ a ρ, good_sequence_properties c a ρ → valuation_conditions_valuation_uniqueness_convergence z η a ρ (v a ρ)) {r1 r2 : ℝ} (h1 : 0 ≤ r1)
    (h2 : r2 < 1) {x : F} (hx : approximation_condition_def z c v r1 r2 x) :
    ∃ C : PadicAlgCl p, 1 ≤ ‖C‖ ∧ ∀ a ρ, good_sequence_properties c a ρ → r1 ≤ max ‖a‖ ‖ρ‖ → max ‖a‖ ‖ρ‖ ≤ r2 →
      v a ρ x ≤ v a ρ (algebraMap _ F C) := by
  obtain ⟨L, m, hm, hL⟩ := hx 1 one_ne_zero
  obtain ⟨M, hM⟩ := polynomial_evaluation_bound_approximation_valuation_bounds_3 z L
  obtain ⟨s0, hs0, term_ihafgl⟩ : ∃ s0 : PadicAlgCl p, s0 ≠ 0 ∧ (m ≠ 0 → ‖s0‖ ≤ r1) := by
    by_cases hm0 : m = 0
    · exact ⟨1, one_ne_zero, fun h => absurd hm0 h⟩
    · have hr1 : 0 < r1 := lt_of_le_of_ne h1 (fun h => hm0 (hm h.symm))
      obtain ⟨s0, hs, hs'⟩ := NormedField.exists_norm_lt (PadicAlgCl p) hr1
      exact ⟨s0, norm_pos_iff.mp hs, fun _ => hs'.le⟩
  obtain ⟨C, hC⟩ := exists_element_with_max_norm (M * s0⁻¹ ^ m) 1
  refine ⟨C, by rw [hC, norm_one]; exact le_max_right _ _, fun a ρ ha hr1 norm_inv_two_real_le_one => ?_⟩
  have hw := boolean_component_weight a ρ ha
  have vle := valuation_respects_padic_norm hw.1 hw.2.1
  obtain ⟨s, hs, hz⟩ := exists_approximation_for_z hw ha.2.1
  have coordinate_satisfies_H : v a ρ z ≤ 1 := by
    have h_coeff_eq_9 : (1 : Γ) = v a ρ (algebraMap (PadicAlgCl p) F 1) := by simp
    rw [hz, h_coeff_eq_9, vle, hs, norm_one]
    linarith
  have hA : v a ρ (aeval z L / z ^ m) ≤ v a ρ (algebraMap _ F (M * s0⁻¹ ^ m)) := by
    rw [div_eq_mul_inv, ← inv_pow]
    simp only [map_mul, map_pow]
    refine mul_le_mul' (hM _ hw.1 hw.2.1 coordinate_satisfies_H) ?_
    by_cases hm0 : m = 0
    · simp [hm0]
    · apply pow_le_pow_left'
      have hzi : v a ρ z⁻¹ = v a ρ (algebraMap _ F s⁻¹) := by
        rw [Valuation.map_inv, hz, map_inv₀, Valuation.map_inv]
      rw [hzi, vle, norm_inv, norm_inv]
      exact inv_anti₀ (norm_pos_iff.mpr hs0) ((term_ihafgl hm0).trans (hs ▸ hr1))
  calc v a ρ x = v a ρ ((x - aeval z L / z ^ m) + aeval z L / z ^ m) := by rw [sub_add_cancel]
    _ ≤ max (v a ρ (x - aeval z L / z ^ m)) (v a ρ (aeval z L / z ^ m)) :=
        Valuation.map_add _ _ _
    _ ≤ v a ρ (algebraMap _ F C) := by
        refine max_le ((hL a ρ ha hr1 norm_inv_two_real_le_one).trans ((vle _ _).mpr ?_))
          (hA.trans ((vle _ _).mpr ?_))
        · rw [hC]; exact le_max_right _ _
        · rw [hC]; exact le_max_left _ _

theorem approximation_closure {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p}
    {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ} {r1 r2 : ℝ} {x : F}
    (h : ∀ ε : PadicAlgCl p, ε ≠ 0 → ∃ y, approximation_condition_def z c v r1 r2 y ∧ ∀ a ρ, good_sequence_properties c a ρ →
      r1 ≤ max ‖a‖ ‖ρ‖ → max ‖a‖ ‖ρ‖ ≤ r2 → v a ρ (x - y) ≤ v a ρ (algebraMap _ F ε)) :
    approximation_condition_def z c v r1 r2 x := by
  intro ε hε
  obtain ⟨y, hy, hxy⟩ := h ε hε
  obtain ⟨L, m, hm, hL⟩ := hy ε hε
  refine ⟨L, m, hm, fun a ρ ha h1 h2 => ?_⟩
  have : x - aeval z L / z ^ m = (x - y) + (y - aeval z L / z ^ m) := by ring
  rw [this]
  exact (Valuation.map_add _ _ _).trans (max_le (hxy a ρ ha h1 h2) (hL a ρ ha h1 h2))

theorem algebra_map_satisfies_approximation_valuation_bounds_3 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p}
    {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ} {r1 r2 : ℝ} (t : PadicAlgCl p) :
    approximation_condition_def z c v r1 r2 (algebraMap _ F t) := by
  intro ε _
  refine ⟨C t, 0, fun _ => rfl, fun a ρ _ _ _ => ?_⟩
  simp

theorem z_satisfies {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p}
    {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ} {r1 r2 : ℝ} :
    approximation_condition_def z c v r1 r2 z := by
  intro ε _
  refine ⟨X, 0, fun _ => rfl, fun a ρ _ _ _ => ?_⟩
  simp

theorem inverse_z_satisfies {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p}
    {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ} {r1 r2 : ℝ} (hr : 0 < r1) :
    approximation_condition_def z c v r1 r2 z⁻¹ := by
  intro ε _
  refine ⟨1, 1, fun h => absurd h hr.ne', fun a ρ _ _ _ => ?_⟩
  simp

theorem sum_closed {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p}
    {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ} {r1 r2 : ℝ} (hz : z ≠ 0) {x y : F}
    (hx : approximation_condition_def z c v r1 r2 x) (hy : approximation_condition_def z c v r1 r2 y) :
    approximation_condition_def z c v r1 r2 (x + y) := by
  intro ε hε
  obtain ⟨L1, m1, hm1, h1⟩ := hx ε hε
  obtain ⟨L2, max_val_second_pair, exponential_inverse_for_level_two, h2⟩ := hy ε hε
  refine ⟨L1 * X ^ max_val_second_pair + L2 * X ^ m1, m1 + max_val_second_pair, fun h => by rw [hm1 h, exponential_inverse_for_level_two h],
    fun a ρ ha hr1 norm_inv_two_real_le_one => ?_⟩
  have : x + y - aeval z (L1 * X ^ max_val_second_pair + L2 * X ^ m1) / z ^ (m1 + max_val_second_pair) =
      (x - aeval z L1 / z ^ m1) + (y - aeval z L2 / z ^ max_val_second_pair) := by
    simp only [map_add, map_mul, map_pow, aeval_X]
    field_simp
    ring
  rw [this]
  exact (Valuation.map_add _ _ _).trans (max_le (h1 a ρ ha hr1 norm_inv_two_real_le_one) (h2 a ρ ha hr1 norm_inv_two_real_le_one))

theorem product_closed_approximation_valuation_bounds_3 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {c : PadicAlgCl p}
    {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    (boolean_component_weight : ∀ a ρ, good_sequence_properties c a ρ → valuation_conditions_valuation_uniqueness_convergence z η a ρ (v a ρ)) {r1 r2 : ℝ} (h1 : 0 ≤ r1)
    (h2 : r2 < 1) {x y : F} (hx : approximation_condition_def z c v r1 r2 x)
    (hy : approximation_condition_def z c v r1 r2 y) : approximation_condition_def z c v r1 r2 (x * y) := by
  intro ε hε
  obtain ⟨low_rank_decomposition_circuit_complexity_encoding_3, destruct_x, hc_quotient⟩ := bounded_element_exists boolean_component_weight h1 h2 hx
  obtain ⟨permutation_coding_structure, h_bounded_element, h_extend_poly_y⟩ := bounded_element_exists boolean_component_weight h1 h2 hy
  obtain ⟨e, he0, he1, h_norm_le_eps⟩ : ∃ e : PadicAlgCl p, e ≠ 0 ∧ ‖e‖ ≤ 1 ∧ ‖e‖ ≤ ‖ε‖ := by
    by_cases h : ‖ε‖ ≤ 1
    · exact ⟨ε, hε, h, le_rfl⟩
    · exact ⟨1, one_ne_zero, by rw [norm_one], by rw [norm_one]; exact le_of_not_ge h⟩
  have h_nonneg_complexity : 0 < ‖low_rank_decomposition_circuit_complexity_encoding_3‖ := by linarith
  have h_norm_pos_4 : 0 < ‖permutation_coding_structure‖ := by linarith
  have h_delta_nonneg : e / (low_rank_decomposition_circuit_complexity_encoding_3 * permutation_coding_structure) ≠ 0 :=
    div_ne_zero he0 (mul_ne_zero (norm_pos_iff.mp h_nonneg_complexity) (norm_pos_iff.mp h_norm_pos_4))
  have h_field_condition : ‖e / (low_rank_decomposition_circuit_complexity_encoding_3 * permutation_coding_structure)‖ = ‖e‖ / (‖low_rank_decomposition_circuit_complexity_encoding_3‖ * ‖permutation_coding_structure‖) := by rw [norm_div, norm_mul]
  have h_nu_exists : ‖e / (low_rank_decomposition_circuit_complexity_encoding_3 * permutation_coding_structure)‖ ≤ ‖permutation_coding_structure‖ := by
    rw [h_field_condition, div_le_iff₀ (mul_pos h_nonneg_complexity h_norm_pos_4)]
    exact he1.trans (one_le_mul_of_one_le_of_one_le h_bounded_element
      (one_le_mul_of_one_le_of_one_le destruct_x h_bounded_element))
  have sub_one_lt_delta : ‖low_rank_decomposition_circuit_complexity_encoding_3 * (e / (low_rank_decomposition_circuit_complexity_encoding_3 * permutation_coding_structure))‖ ≤ ‖ε‖ := by
    rw [norm_mul, h_field_condition]
    calc ‖low_rank_decomposition_circuit_complexity_encoding_3‖ * (‖e‖ / (‖low_rank_decomposition_circuit_complexity_encoding_3‖ * ‖permutation_coding_structure‖)) = ‖e‖ / ‖permutation_coding_structure‖ := by field_simp
      _ ≤ ‖e‖ := div_le_self (norm_nonneg _) h_bounded_element
      _ ≤ ‖ε‖ := h_norm_le_eps
  have h_scaled_norm_le_eps : ‖e / (low_rank_decomposition_circuit_complexity_encoding_3 * permutation_coding_structure) * permutation_coding_structure‖ ≤ ‖ε‖ := by
    rw [norm_mul, h_field_condition]
    calc ‖e‖ / (‖low_rank_decomposition_circuit_complexity_encoding_3‖ * ‖permutation_coding_structure‖) * ‖permutation_coding_structure‖ = ‖e‖ / ‖low_rank_decomposition_circuit_complexity_encoding_3‖ := by field_simp
      _ ≤ ‖e‖ := div_le_self (norm_nonneg _) destruct_x
      _ ≤ ‖ε‖ := h_norm_le_eps
  obtain ⟨L1, m1, hm1, complexification_tensor_lift⟩ := hx (e / (low_rank_decomposition_circuit_complexity_encoding_3 * permutation_coding_structure)) h_delta_nonneg
  obtain ⟨L2, max_val_second_pair, exponential_inverse_for_level_two, hL2⟩ := hy (e / (low_rank_decomposition_circuit_complexity_encoding_3 * permutation_coding_structure)) h_delta_nonneg
  refine ⟨L1 * L2, m1 + max_val_second_pair, fun h => by rw [hm1 h, exponential_inverse_for_level_two h], fun a ρ ha hr1 norm_inv_two_real_le_one => ?_⟩
  have hw := boolean_component_weight a ρ ha
  have vle := valuation_respects_padic_norm hw.1 hw.2.1
  have hAB : aeval z (L1 * L2) / z ^ (m1 + max_val_second_pair) =
      (aeval z L1 / z ^ m1) * (aeval z L2 / z ^ max_val_second_pair) := by
    rw [map_mul, pow_add, mul_div_mul_comm]
  have hB : v a ρ (aeval z L2 / z ^ max_val_second_pair) ≤ v a ρ (algebraMap _ F permutation_coding_structure) := by
    have : aeval z L2 / z ^ max_val_second_pair = y - (y - aeval z L2 / z ^ max_val_second_pair) := by ring
    rw [this]
    exact (Valuation.map_sub _ _ _).trans (max_le (h_extend_poly_y a ρ ha hr1 norm_inv_two_real_le_one)
      ((hL2 a ρ ha hr1 norm_inv_two_real_le_one).trans ((vle _ _).mpr h_nu_exists)))
  rw [hAB, show x * y - (aeval z L1 / z ^ m1) * (aeval z L2 / z ^ max_val_second_pair) =
    x * (y - aeval z L2 / z ^ max_val_second_pair) + (x - aeval z L1 / z ^ m1) * (aeval z L2 / z ^ max_val_second_pair) by ring]
  refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
  · rw [map_mul]
    refine (mul_le_mul' (hc_quotient a ρ ha hr1 norm_inv_two_real_le_one) (hL2 a ρ ha hr1 norm_inv_two_real_le_one)).trans ?_
    refine (?_ : _ = v a ρ (algebraMap _ F (low_rank_decomposition_circuit_complexity_encoding_3 * (e / (low_rank_decomposition_circuit_complexity_encoding_3 * permutation_coding_structure))))).trans_le
      ((vle _ _).mpr sub_one_lt_delta)
    simp only [map_mul]
  · rw [map_mul]
    refine (mul_le_mul' (complexification_tensor_lift a ρ ha hr1 norm_inv_two_real_le_one) hB).trans ?_
    refine (?_ : _ = v a ρ (algebraMap _ F (e / (low_rank_decomposition_circuit_complexity_encoding_3 * permutation_coding_structure) * permutation_coding_structure))).trans_le
      ((vle _ _).mpr h_scaled_norm_le_eps)
    simp only [map_mul]

theorem power_closed {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {c : PadicAlgCl p}
    {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    (boolean_component_weight : ∀ a ρ, good_sequence_properties c a ρ → valuation_conditions_valuation_uniqueness_convergence z η a ρ (v a ρ)) {r1 r2 : ℝ} (h1 : 0 ≤ r1)
    (h2 : r2 < 1) {x : F} (hx : approximation_condition_def z c v r1 r2 x) (n : ℕ) :
    approximation_condition_def z c v r1 r2 (x ^ n) := by
  induction n with
  | zero => simpa using algebra_map_satisfies_approximation_valuation_bounds_3 (z := z) (c := c) (v := v) (r1 := r1) (r2 := r2) 1
  | succ n ih => rw [pow_succ]; exact product_closed_approximation_valuation_bounds_3 boolean_component_weight h1 h2 ih hx

theorem inverse_shift_small_norm {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : minimal_polynomial_condition_valuation_derivation_framework z c η Φ)
    {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    (boolean_component_weight : ∀ a ρ, good_sequence_properties c a ρ → valuation_conditions_valuation_uniqueness_convergence z η a ρ (v a ρ)) {r1 r2 : ℝ} (h1 : 0 ≤ r1)
    (h2 : r2 < 1) (γ : PadicAlgCl p) (hγ : ‖γ‖ < r1) :
    approximation_condition_def z c v r1 r2 (z - algebraMap _ F γ)⁻¹ := by
  have hr1 : 0 < r1 := lt_of_le_of_lt (norm_nonneg _) hγ
  have norm_nonneg_z : z ≠ 0 := fun h => hE.free (by rw [h]; exact isAlgebraic_zero)
  have h_coord_satisfies : z - algebraMap _ F γ ≠ 0 :=
    sub_ne_zero.mpr fun h => hE.free (by rw [h]; exact isAlgebraic_algebraMap γ)
  have fiber_product_construction : ∀ N : ℕ, (z - algebraMap _ F γ)⁻¹ -
      ∑ k ∈ Finset.range N, algebraMap _ F (γ ^ k) * z⁻¹ ^ (k + 1) =
      algebraMap _ F γ ^ N * z⁻¹ ^ N * (z - algebraMap _ F γ)⁻¹ := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have key : (z - algebraMap _ F γ)⁻¹ - z⁻¹ =
          algebraMap _ F γ * z⁻¹ * (z - algebraMap _ F γ)⁻¹ := by
        rw [inv_sub_inv h_coord_satisfies norm_nonneg_z, div_eq_mul_inv, mul_inv]
        ring
      rw [Finset.sum_range_succ, ← sub_sub, ih, map_pow]
      linear_combination (algebraMap _ F γ ^ N * z⁻¹ ^ N) * key
  apply approximation_closure
  intro ε hε
  have hq : ‖γ‖ / r1 < 1 := (div_lt_one hr1).mpr hγ
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (mul_pos (norm_pos_iff.mpr hε) hr1) hq
  refine ⟨∑ k ∈ Finset.range N, algebraMap _ F (γ ^ k) * z⁻¹ ^ (k + 1), ?_,
    fun a ρ ha h_rprime_le_card discriminant_eq => ?_⟩
  · apply Finset.sum_induction _ (approximation_condition_def z c v r1 r2)
    · intro x y hx hy
      exact sum_closed norm_nonneg_z hx hy
    · simpa using algebra_map_satisfies_approximation_valuation_bounds_3 (z := z) (c := c) (v := v) (r1 := r1) (r2 := r2) 0
    · intro k _
      exact product_closed_approximation_valuation_bounds_3 boolean_component_weight h1 h2 (algebra_map_satisfies_approximation_valuation_bounds_3 _)
        (power_closed boolean_component_weight h1 h2 (inverse_z_satisfies hr1) _)
  · have hw := boolean_component_weight a ρ ha
    have vle := valuation_respects_padic_norm hw.1 hw.2.1
    obtain ⟨s, hs, h_val_bound_11⟩ := exists_approximation_for_z hw ha.2.1
    obtain ⟨u, hu, hvu⟩ := exists_approximation_for_shift hw ha.2.1 γ
    have key : max ‖a - γ‖ ‖ρ‖ = max ‖a‖ ‖ρ‖ := by
      rcases lt_or_ge ‖γ‖ ‖a‖ with h | h
      · have : ‖a - γ‖ = ‖a‖ := by
          rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
            (by rw [norm_neg]; exact ne_of_gt h), norm_neg, max_eq_left h.le]
        rw [this]
      · have hle : ‖a - γ‖ ≤ ‖γ‖ := by
          rw [sub_eq_add_neg]
          exact (IsUltrametricDist.norm_add_le_max _ _).trans
            (by rw [norm_neg]; exact max_le h le_rfl)
        have hρ : ‖γ‖ < ‖ρ‖ := by
          rcases le_total ‖a‖ ‖ρ‖ with h' | h'
          · rw [max_eq_right h'] at h_rprime_le_card
            linarith
          · rw [max_eq_left h'] at h_rprime_le_card
            linarith
        rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    rw [fiber_product_construction N]
    have complex_sign_to_zmod2 : v a ρ (algebraMap _ F γ ^ N * z⁻¹ ^ N * (z - algebraMap _ F γ)⁻¹) =
        v a ρ (algebraMap _ F (γ ^ N * s⁻¹ ^ N * u⁻¹)) := by
      simp only [map_mul, map_pow, map_inv₀, h_val_bound_11, hvu]
    rw [complex_sign_to_zmod2, vle, norm_mul, norm_mul, norm_pow, norm_pow, norm_inv, norm_inv, hs, hu, key]
    have h_r_nonneg : 0 < max ‖a‖ ‖ρ‖ := lt_of_lt_of_le hr1 h_rprime_le_card
    calc ‖γ‖ ^ N * (max ‖a‖ ‖ρ‖)⁻¹ ^ N * (max ‖a‖ ‖ρ‖)⁻¹ ≤ ‖γ‖ ^ N * r1⁻¹ ^ N * r1⁻¹ := by
          gcongr
      _ = (‖γ‖ / r1) ^ N / r1 := by rw [div_pow]; simp only [div_eq_mul_inv, inv_pow]
      _ ≤ ‖ε‖ := by rw [div_le_iff₀ hr1]; exact hN.le

theorem inverse_shift_large_norm {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : minimal_polynomial_condition_valuation_derivation_framework z c η Φ)
    {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    (boolean_component_weight : ∀ a ρ, good_sequence_properties c a ρ → valuation_conditions_valuation_uniqueness_convergence z η a ρ (v a ρ)) {r1 r2 : ℝ} (h1 : 0 ≤ r1)
    (h12 : r1 ≤ r2) (h2 : r2 < 1) (γ : PadicAlgCl p) (hγ : r2 < ‖γ‖) :
    approximation_condition_def z c v r1 r2 (z - algebraMap _ F γ)⁻¹ := by
  have h_diag_bound : 0 < ‖γ‖ := by linarith
  have teichmuller_ne_zero : γ ≠ 0 := norm_pos_iff.mp h_diag_bound
  have norm_nonneg_z : z ≠ 0 := fun h => hE.free (by rw [h]; exact isAlgebraic_zero)
  have h_coord_satisfies : z - algebraMap _ F γ ≠ 0 :=
    sub_ne_zero.mpr fun h => hE.free (by rw [h]; exact isAlgebraic_algebraMap γ)
  have alg_map_ne_zero_4 : algebraMap (PadicAlgCl p) F γ ≠ 0 := (_root_.map_ne_zero _).mpr teichmuller_ne_zero
  have fiber_product_construction : ∀ N : ℕ, (z - algebraMap _ F γ)⁻¹ -
      ∑ k ∈ Finset.range N, algebraMap _ F (-(γ⁻¹ ^ (k + 1))) * z ^ k =
      z ^ N * algebraMap _ F γ⁻¹ ^ N * (z - algebraMap _ F γ)⁻¹ := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have key : (z - algebraMap _ F γ)⁻¹ + (algebraMap _ F γ)⁻¹ =
          z * (algebraMap _ F γ)⁻¹ * (z - algebraMap _ F γ)⁻¹ := by
        rw [inv_add_inv h_coord_satisfies alg_map_ne_zero_4, div_eq_mul_inv, mul_inv]
        ring
      rw [Finset.sum_range_succ, ← sub_sub, ih]
      simp only [map_neg, map_pow, map_inv₀]
      linear_combination (z ^ N * (algebraMap _ F γ)⁻¹ ^ N) * key
  apply approximation_closure
  intro ε hε
  have hq : r2 / ‖γ‖ < 1 := (div_lt_one h_diag_bound).mpr hγ
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (mul_pos (norm_pos_iff.mpr hε) h_diag_bound) hq
  refine ⟨∑ k ∈ Finset.range N, algebraMap _ F (-(γ⁻¹ ^ (k + 1))) * z ^ k, ?_,
    fun a ρ ha h_rprime_le_card discriminant_eq => ?_⟩
  · apply Finset.sum_induction _ (approximation_condition_def z c v r1 r2)
    · intro x y hx hy
      exact sum_closed norm_nonneg_z hx hy
    · simpa using algebra_map_satisfies_approximation_valuation_bounds_3 (z := z) (c := c) (v := v) (r1 := r1) (r2 := r2) 0
    · intro k _
      exact product_closed_approximation_valuation_bounds_3 boolean_component_weight h1 h2 (algebra_map_satisfies_approximation_valuation_bounds_3 _)
        (power_closed boolean_component_weight h1 h2 z_satisfies _)
  · have hw := boolean_component_weight a ρ ha
    have vle := valuation_respects_padic_norm hw.1 hw.2.1
    obtain ⟨s, hs, h_val_bound_11⟩ := exists_approximation_for_z hw ha.2.1
    obtain ⟨u, hu, hvu⟩ := exists_approximation_for_shift hw ha.2.1 γ
    have ha' : ‖a‖ < ‖γ‖ := lt_of_le_of_lt ((le_max_left _ _).trans discriminant_eq) hγ
    have h_one_le_rho : ‖ρ‖ < ‖γ‖ := lt_of_le_of_lt ((le_max_right _ _).trans discriminant_eq) hγ
    have key : max ‖a - γ‖ ‖ρ‖ = ‖γ‖ := by
      have : ‖a - γ‖ = ‖γ‖ := by
        rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
          (by rw [norm_neg]; exact ne_of_lt ha'), norm_neg, max_eq_right ha'.le]
      rw [this, max_eq_left h_one_le_rho.le]
    rw [fiber_product_construction N]
    have complex_sign_to_zmod2 : v a ρ (z ^ N * algebraMap _ F γ⁻¹ ^ N * (z - algebraMap _ F γ)⁻¹) =
        v a ρ (algebraMap _ F (s ^ N * γ⁻¹ ^ N * u⁻¹)) := by
      simp only [map_mul, map_pow, map_inv₀, h_val_bound_11, hvu]
    rw [complex_sign_to_zmod2, vle, norm_mul, norm_mul, norm_pow, norm_pow, norm_inv, norm_inv, hu, key]
    calc ‖s‖ ^ N * ‖γ‖⁻¹ ^ N * ‖γ‖⁻¹ ≤ r2 ^ N * ‖γ‖⁻¹ ^ N * ‖γ‖⁻¹ := by
          gcongr
          rw [hs]
          exact discriminant_eq
      _ = (r2 / ‖γ‖) ^ N / ‖γ‖ := by rw [div_pow]; simp only [div_eq_mul_inv, inv_pow]
      _ ≤ ‖ε‖ := by rw [div_le_iff₀ h_diag_bound]; exact hN.le

theorem ring_closure {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : minimal_polynomial_condition_valuation_derivation_framework z c η Φ) {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    (boolean_component_weight : ∀ a ρ, good_sequence_properties c a ρ → valuation_conditions_valuation_uniqueness_convergence z η a ρ (v a ρ))
    {r1 r2 : ℝ} (h1 : 0 ≤ r1) (h12 : r1 ≤ r2) (h2 : r2 < 1) (hc : c = 0 ∨ ‖c‖ < r1) :
    (∀ t : PadicAlgCl p, approximation_condition_def z c v r1 r2 (algebraMap _ F t)) ∧ approximation_condition_def z c v r1 r2 z ∧
    (0 < r1 → approximation_condition_def z c v r1 r2 z⁻¹) ∧
    (∀ γ : PadicAlgCl p, ‖γ‖ < r1 ∨ r2 < ‖γ‖ → approximation_condition_def z c v r1 r2 (z - algebraMap _ F γ)⁻¹) ∧
    (∀ x y : F, approximation_condition_def z c v r1 r2 x → approximation_condition_def z c v r1 r2 y → approximation_condition_def z c v r1 r2 (x + y)) ∧
    ∀ x y : F, approximation_condition_def z c v r1 r2 x → approximation_condition_def z c v r1 r2 y → approximation_condition_def z c v r1 r2 (x * y) := by
  have norm_nonneg_z : z ≠ 0 := fun h => hE.free (by rw [h]; exact isAlgebraic_zero)
  refine ⟨fun t => algebra_map_satisfies_approximation_valuation_bounds_3 t, z_satisfies, fun hr => inverse_z_satisfies hr,
    fun γ hγ => ?_, fun x y hx hy => sum_closed norm_nonneg_z hx hy,
    fun x y hx hy => product_closed_approximation_valuation_bounds_3 boolean_component_weight h1 h2 hx hy⟩
  rcases hγ with hγ | hγ
  · exact inverse_shift_small_norm hE boolean_component_weight h1 h2 γ hγ
  · exact inverse_shift_large_norm hE boolean_component_weight h1 h12 h2 γ hγ

theorem valuation_order_on_gamma {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (h1 : log_cubed_bound γ ≤ log_cubed_bound δ)
    (h2 : valuation_int_part γ = 0) (h3 : valuation_int_part δ = 0) : γ ≤ δ := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hδ
  have rank_subset_le : log_cubed_bound (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
    simp [log_cubed_bound]
  have hensel_lift_result : log_cubed_bound (y : Γ) = (ofLex (Multiplicative.toAdd y)).1 := by
    simp [log_cubed_bound]
  have hypothesis_2 : valuation_int_part (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
    simp [valuation_int_part]
  have h_y_ge_o : valuation_int_part (y : Γ) = -(ofLex (Multiplicative.toAdd y)).2 := by
    simp [valuation_int_part]
  rw [rank_subset_le, hensel_lift_result] at h1
  rw [hypothesis_2, neg_eq_zero] at h2
  rw [h_y_ge_o, neg_eq_zero] at h3
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  rcases h1.lt_or_eq with h | h
  · left
    exact h
  · right
    exact ⟨h, by simp [h2, h3]⟩

theorem valuation_le_of_norm_le {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {w w' : Valuation F Γ} (hw : ∀ g, valuation_int_part (w g) = 0)
    (hwl : ∀ t : PadicAlgCl p, log_cubed_bound (w (algebraMap _ F t)) = Real.log ‖t‖)
    (hw' : ∀ g, valuation_int_part (w' g) = 0)
    (h_final_3 : ∀ t : PadicAlgCl p, log_cubed_bound (w' (algebraMap _ F t)) = Real.log ‖t‖)
    {t t' : PadicAlgCl p} (h : ‖t‖ ≤ ‖t'‖) :
    w (algebraMap _ F t) ≤ w' (algebraMap _ F t') := by
  by_cases ht : t = 0
  · rw [ht, map_zero, map_zero]
    exact zero_le
  have ht' : t' ≠ 0 := by
    rintro rfl
    rw [norm_zero] at h
    exact ht (norm_le_zero_iff.mp h)
  apply valuation_order_on_gamma ((Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr ht))
    ((Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr ht')) _ (hw _) (hw' _)
  rw [hwl, h_final_3]
  exact Real.log_le_log (norm_pos_iff.mpr ht) h

theorem valuation_aeval_via_taylor_support {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {a s : PadicAlgCl p} {w : Valuation F Γ}
    (hw : valuation_conditions_valuation_uniqueness_convergence z η a s w) (hs : s ≠ 0) (L : (PadicAlgCl p)[X]) :
    w (aeval z L) = ((taylor a L).comp (C s * X)).support.sup
      fun n => w (algebraMap _ F (((taylor a L).comp (C s * X)).coeff n)) := by
  have hs' : algebraMap _ F s ≠ 0 := (_root_.map_ne_zero _).mpr hs
  have key : aeval ((z - algebraMap _ F a) / algebraMap _ F s) ((taylor a L).comp (C s * X)) =
      aeval z L := by
    rw [Polynomial.aeval_comp, taylor_apply, Polynomial.aeval_comp]
    congr 1
    simp only [map_add, map_mul, aeval_C, aeval_X]
    field_simp
    ring_nf
  rw [← key, hw.2.2.1]

theorem valuation_aeval_monotone_in_scale {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {a σ ρ : PadicAlgCl p} {w w' : Valuation F Γ}
    (hw : valuation_conditions_valuation_uniqueness_convergence z η a σ w) (hw' : valuation_conditions_valuation_uniqueness_convergence z η a ρ w') (hσ : σ ≠ 0) (hρ : ρ ≠ 0)
    (h : ‖σ‖ ≤ ‖ρ‖) (L : (PadicAlgCl p)[X]) : w (aeval z L) ≤ w' (aeval z L) := by
  rw [valuation_aeval_via_taylor_support hw hσ, valuation_aeval_via_taylor_support hw' hρ]
  apply Finset.sup_le
  intro n hn
  rw [Polynomial.mem_support_iff, comp_C_mul_X_coeff] at hn
  have hT : (taylor a L).coeff n ≠ 0 := left_ne_zero_of_mul hn
  have hn' : n ∈ ((taylor a L).comp (C ρ * X)).support := by
    rw [Polynomial.mem_support_iff, comp_C_mul_X_coeff]
    exact mul_ne_zero hT (pow_ne_zero _ hρ)
  refine le_trans ?_ (Finset.le_sup hn')
  apply valuation_le_of_norm_le hw.1 hw.2.1 hw'.1 hw'.2.1
  rw [comp_C_mul_X_coeff, comp_C_mul_X_coeff, norm_mul, norm_mul, norm_pow, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h n) (norm_nonneg _)

theorem valuation_z_eq_scale_when_norm_dominated {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {a s : PadicAlgCl p} {w : Valuation F Γ}
    (hw : valuation_conditions_valuation_uniqueness_convergence z η a s w) (hs : s ≠ 0) (ha : a ≠ 0) (h : ‖s‖ ≤ ‖a‖) :
    w z = w (algebraMap _ F a) := by
  have e := valuation_aeval_via_taylor_support hw hs X
  rw [aeval_X] at e
  rw [e]
  apply le_antisymm
  · apply Finset.sup_le
    intro n _
    apply valuation_le_of_norm_le hw.1 hw.2.1 hw.1 hw.2.1
    rw [comp_C_mul_X_coeff, taylor_X]
    rcases n with _ | _ | n
    · simp
    · simpa using h
    · simp [coeff_X]
  · have h0 : 0 ∈ ((taylor a (X : (PadicAlgCl p)[X])).comp (C s * X)).support := by
      rw [Polynomial.mem_support_iff, comp_C_mul_X_coeff, taylor_X]
      simpa using ha
    refine le_trans ?_ (Finset.le_sup h0)
    apply valuation_le_of_norm_le hw.1 hw.2.1 hw.1 hw.2.1
    rw [comp_C_mul_X_coeff, taylor_X]
    simp

theorem valuation_div_z_pow_monotone {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : minimal_polynomial_condition_valuation_derivation_framework z c η Φ) {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    (boolean_component_weight : ∀ a ρ, good_sequence_properties c a ρ → valuation_conditions_valuation_uniqueness_convergence z η a ρ (v a ρ))
    (L : (PadicAlgCl p)[X]) (m : ℕ) {a σ ρ : PadicAlgCl p} (hσ : good_sequence_properties c a σ) (hρ : good_sequence_properties c a ρ)
    (sigma_lt_rho : ‖σ‖ ≤ ‖ρ‖) (hm : m = 0 ∨ ‖ρ‖ ≤ ‖a‖) :
    v a σ (aeval z L / z ^ m) ≤ v a ρ (aeval z L / z ^ m) := by
  have h_sigma_exists : σ ≠ 0 := hσ.2.1
  have h_delta_bound_4 : ρ ≠ 0 := hρ.2.1
  have h_w_sigma_zero := boolean_component_weight a σ hσ
  have h_norm_lt_rho := boolean_component_weight a ρ hρ
  have hL := valuation_aeval_monotone_in_scale h_w_sigma_zero h_norm_lt_rho h_sigma_exists h_delta_bound_4 sigma_lt_rho L
  have hz : v a σ (z ^ m) = v a ρ (z ^ m) := by
    rcases hm with rfl | hm
    · simp
    have ha : a ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hm
      exact h_delta_bound_4 (norm_le_zero_iff.mp hm)
    rw [map_pow, map_pow, valuation_z_eq_scale_when_norm_dominated h_w_sigma_zero h_sigma_exists ha (sigma_lt_rho.trans hm),
      valuation_z_eq_scale_when_norm_dominated h_norm_lt_rho h_delta_bound_4 ha hm]
    congr 1
    exact le_antisymm (valuation_le_of_norm_le h_w_sigma_zero.1 h_w_sigma_zero.2.1 h_norm_lt_rho.1 h_norm_lt_rho.2.1 le_rfl)
      (valuation_le_of_norm_le h_norm_lt_rho.1 h_norm_lt_rho.2.1 h_w_sigma_zero.1 h_w_sigma_zero.2.1 le_rfl)
  rw [map_div₀, map_div₀, hz, div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_left hL _

theorem valuation_order_iff_log_order {γ γ' : Γ} (h0 : γ ≠ 0) (k_nonneg : γ' ≠ 0) (specialized_chart_implication : valuation_int_part γ = 0)
    (h_valuation_zero_4 : valuation_int_part γ' = 0) : γ ≤ γ' ↔ log_cubed_bound γ ≤ log_cubed_bound γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp k_nonneg
  have hl : ∀ x : Multiplicative (ℝ ×ₗ ℤ), log_cubed_bound (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
    intro x
    simp [log_cubed_bound]
  have ho : ∀ x : Multiplicative (ℝ ×ₗ ℤ), valuation_int_part (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
    intro x
    simp [valuation_int_part]
  rw [ho, neg_eq_zero] at specialized_chart_implication h_valuation_zero_4
  rw [hl, hl, WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact h.le
    · exact h.le
  · intro h
    rcases h.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, by simp [specialized_chart_implication, h_valuation_zero_4]⟩

theorem valuation_eq_of_log_eq {γ γ' : Γ} (h0 : γ ≠ 0) (k_nonneg : γ' ≠ 0) (specialized_chart_implication : valuation_int_part γ = 0)
    (h_valuation_zero_4 : valuation_int_part γ' = 0) (hl : log_cubed_bound γ = log_cubed_bound γ') : γ = γ' :=
  le_antisymm ((valuation_order_iff_log_order h0 k_nonneg specialized_chart_implication h_valuation_zero_4).2 hl.le)
    ((valuation_order_iff_log_order k_nonneg h0 h_valuation_zero_4 specialized_chart_implication).2 hl.ge)

theorem norm_le_iff_valuation_le {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {w : Valuation F Γ} (specialized_chart_implication : ∀ g, valuation_int_part (w g) = 0)
    (hlg : ∀ t : PadicAlgCl p, log_cubed_bound (w (algebraMap _ F t)) = Real.log ‖t‖) (t t' : PadicAlgCl p) :
    ‖t‖ ≤ ‖t'‖ ↔ w (algebraMap _ F t) ≤ w (algebraMap _ F t') := by
  by_cases ht : t = 0
  · rw [ht, norm_zero, map_zero, map_zero]
    exact iff_of_true (norm_nonneg _) zero_le'
  have hw : w (algebraMap _ F t) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr ht)
  by_cases ht' : t' = 0
  · rw [ht', norm_zero, map_zero, map_zero]
    exact iff_of_false (not_le.mpr (norm_pos_iff.mpr ht)) (not_le.mpr (zero_lt_iff.mpr hw))
  rw [valuation_order_iff_log_order hw ((Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr ht'))
    (specialized_chart_implication _) (specialized_chart_implication _), hlg, hlg]
  exact (Real.log_le_log_iff (norm_pos_iff.mpr ht) (norm_pos_iff.mpr ht')).symm

theorem valuation_scale_and_diff_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {a ρ : PadicAlgCl p} {w : Valuation F Γ}
    (hw : valuation_conditions_valuation_uniqueness_convergence z η a ρ w) (hρ : ρ ≠ 0) (β : PadicAlgCl p) :
    w (algebraMap _ F ρ) ≤ w (z - algebraMap _ F β) ∧
      w (algebraMap _ F (a - β)) ≤ w (z - algebraMap _ F β) := by
  have e := hw.2.2.1 (C ρ * X + C (a - β))
  have h_one_le_rho : algebraMap (PadicAlgCl p) F ρ ≠ 0 := (_root_.map_ne_zero _).mpr hρ
  have h : aeval ((z - algebraMap _ F a) / algebraMap _ F ρ) (C ρ * X + C (a - β)) =
      z - algebraMap _ F β := by
    have h2 : algebraMap (PadicAlgCl p) F ρ * ((z - algebraMap _ F a) / algebraMap _ F ρ) =
        z - algebraMap _ F a := by
      field_simp
    rw [map_add, map_mul, aeval_C, aeval_X, aeval_C, h2, map_sub]
    ring
  rw [h] at e
  rw [e]
  constructor
  · have hm : 1 ∈ (C ρ * X + C (a - β)).support := by
      rw [Polynomial.mem_support_iff]
      simp [hρ]
    have := Finset.le_sup (f := fun n => w (algebraMap _ F ((C ρ * X + C (a - β)).coeff n))) hm
    simpa using this
  · by_cases hab : a - β = 0
    · rw [hab, map_zero, map_zero]
      exact zero_le'
    · have hm : 0 ∈ (C ρ * X + C (a - β)).support := by
        rw [Polynomial.mem_support_iff]
        simp [hab]
      have := Finset.le_sup (f := fun n => w (algebraMap _ F ((C ρ * X + C (a - β)).coeff n))) hm
      simpa using this

theorem valuation_aeval_bounded_by_one {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {w : Valuation F Γ} (hz : w z ≤ 1)
    (hc : ∀ t : PadicAlgCl p, w (algebraMap _ F t) ≤ 1) (M : (PadicAlgCl p)[X]) :
    w (aeval z M) ≤ 1 := by
  refine Polynomial.induction_on M ?_ ?_ ?_
  · intro a
    rw [aeval_C]
    exact hc a
  · intro P Q hP hQ
    rw [map_add]
    exact (w.map_add _ _).trans (max_le hP hQ)
  · intro n a h
    have e : aeval z (C a * X ^ (n + 1)) = aeval z (C a * X ^ n) * z := by
      simp [pow_succ, mul_assoc]
    rw [e, map_mul]
    calc _ ≤ (1 : Γ) * 1 := mul_le_mul' h hz
      _ = 1 := one_mul 1

theorem exists_polynomial_approximation_approximation_valuation_bounds_3 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} (hz : z ≠ 0) (β : PadicAlgCl p) (L : (PadicAlgCl p)[X])
    (m : ℕ) (hm : β ≠ 0 ∨ m = 0) :
    ∃ M : (PadicAlgCl p)[X], ∃ t : PadicAlgCl p, t = L.eval β / β ^ m ∧
      (z - algebraMap _ F β) * (aeval z M / z ^ m) = aeval z L / z ^ m - algebraMap _ F t := by
  have hb : β ^ m ≠ 0 := by
    rcases hm with h | h
    · exact pow_ne_zero _ h
    · rw [h, pow_zero]
      exact one_ne_zero
  have bounded_integral_power_and_root : (L - C (L.eval β / β ^ m) * X ^ m).IsRoot β := by
    simp [IsRoot, hb]
  refine ⟨(L - C (L.eval β / β ^ m) * X ^ m) /ₘ (X - C β), L.eval β / β ^ m, rfl, ?_⟩
  have e := congrArg (aeval z) (mul_divByMonic_eq_iff_isRoot.mpr bounded_integral_power_and_root)
  rw [map_mul, map_sub, map_sub, map_mul, aeval_X, aeval_C, aeval_C, map_pow, aeval_X] at e
  rw [← mul_div_assoc, e, sub_div, mul_div_assoc, div_self (pow_ne_zero _ hz), mul_one]

theorem valuation_div_z_pow_dominated_by_zero_scale {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : minimal_polynomial_condition_valuation_derivation_framework z c η Φ)
    {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    (boolean_component_weight : ∀ a ρ, good_sequence_properties c a ρ → valuation_conditions_valuation_uniqueness_convergence z η a ρ (v a ρ)) (L : (PadicAlgCl p)[X]) (m : ℕ)
    {r2 : ℝ} (h2 : r2 < 1) {a ρ : PadicAlgCl p} (hρ : good_sequence_properties c a ρ) (norm_inv_two_real_le_one : max ‖a‖ ‖ρ‖ ≤ r2) :
    ∃ s, good_sequence_properties c 0 s ∧ ‖s‖ = max ‖a‖ ‖ρ‖ ∧
      v a ρ (aeval z L / z ^ m) ≤ v 0 s (aeval z L / z ^ m) := by
  rcases le_or_gt ‖a‖ ‖ρ‖ with h | h
  · have hA : good_sequence_properties c 0 ρ := by
      refine ⟨Or.inr rfl, hρ.2.1, hρ.2.2.1, ?_⟩
      rw [norm_zero, max_eq_right (norm_nonneg _)]
      have := hρ.2.2.2
      rwa [max_eq_right h] at this
    refine ⟨ρ, hA, (max_eq_right h).symm, ?_⟩
    rw [valuation_uniqueness_under_conditions hE hρ hA rfl (by rw [sub_zero]; exact h) (boolean_component_weight a ρ hρ) (boolean_component_weight 0 ρ hA)]
  · have ha0 : a ≠ 0 := by
      rintro rfl
      rw [norm_zero] at h
      exact (not_lt.mpr (norm_nonneg ρ)) h
    have h_deriv_on_ratfunc : max ‖a‖ ‖ρ‖ = ‖a‖ := max_eq_left h.le
    have hca : ‖c‖ < ‖a‖ := by
      have := hρ.2.2.2
      rwa [h_deriv_on_ratfunc] at this
    have imaginary_part_inequality : ‖a‖ < 1 := lt_of_le_of_lt (by rw [← h_deriv_on_ratfunc]; exact norm_inv_two_real_le_one) h2
    have hAa : good_sequence_properties c a a := ⟨hρ.1, ha0, imaginary_part_inequality, by rw [max_self]; exact hca⟩
    have h_poly_coeff_nonneg : good_sequence_properties c 0 a :=
      ⟨Or.inr rfl, ha0, imaginary_part_inequality, by rw [norm_zero, max_eq_right (norm_nonneg _)]; exact hca⟩
    refine ⟨a, h_poly_coeff_nonneg, h_deriv_on_ratfunc.symm, ?_⟩
    rw [← valuation_uniqueness_under_conditions hE hAa h_poly_coeff_nonneg rfl (le_of_eq (by rw [sub_zero])) (boolean_component_weight a a hAa) (boolean_component_weight 0 a h_poly_coeff_nonneg)]
    exact valuation_div_z_pow_monotone hE boolean_component_weight L m hρ hAa h.le (Or.inr le_rfl)

theorem eval_div_pow_norm_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : minimal_polynomial_condition_valuation_derivation_framework z c η Φ)
    {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ} {u : PadicAlgCl p → Valuation F Γ}
    (boolean_component_weight : ∀ a ρ, good_sequence_properties c a ρ → valuation_conditions_valuation_uniqueness_convergence z η a ρ (v a ρ)) (hu : ∀ a, stabilized_up_to_n c a → residue_conditions z η a (u a))
    {β : PadicAlgCl p} (hβ : stabilized_up_to_n c β) (x : F) (h_last_5 : u β x < 1) (L : (PadicAlgCl p)[X]) (m : ℕ)
    (hm : β ≠ 0 ∨ m = 0) (δ : PadicAlgCl p) {μ : ℝ} (hμ : 0 < μ)
    (hL : ∀ σ, good_sequence_properties c β σ → ‖σ‖ < μ →
      v β σ (x - aeval z L / z ^ m) ≤ v β σ (algebraMap _ F δ)) :
    ‖L.eval β / β ^ m‖ ≤ ‖δ‖ := by
  have hz : z ≠ 0 := by
    intro h
    exact hE.free (by
      rw [h, ← map_zero (algebraMap (PadicAlgCl p) F)]
      exact isAlgebraic_algebraMap 0)
  obtain ⟨M, t0, height_of_finite_family_nonneg, hM⟩ := exists_polynomial_approximation_approximation_valuation_bounds_3 hz β L m hm
  rw [← height_of_finite_family_nonneg]
  by_cases h0 : t0 = 0
  · rw [h0, norm_zero]
    exact norm_nonneg _
  have hP := (hu β hβ).1
  have nonunit_shift_preserves_nonunit : ∀ t : PadicAlgCl p, t ≠ 0 → u β (algebraMap _ F t) = 1 := fun t ht =>
    valuation_eq_one_from_vanishing ((Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr ht)) (hP.1 _)
      (hP.2 t)
  have uc1 : ∀ t : PadicAlgCl p, u β (algebraMap _ F t) ≤ 1 := by
    intro t
    by_cases ht : t = 0
    · rw [ht, map_zero, map_zero]
      exact zero_le'
    · exact (nonunit_shift_preserves_nonunit t ht).le
  have hzb : u β (z - algebraMap _ F β) < 1 := by
    have kernel_nonzero_3 : u β (z - algebraMap _ F β) ≠ 0 := by
      intro h1
      have := (hu β hβ).2.1
      rw [h1] at this
      simp [valuation_int_part] at this
    exact valuation_lt_one_from_positive kernel_nonzero_3 (hP.1 _) (by rw [(hu β hβ).2.1]; exact one_pos)
  have coordinate_satisfies_H : u β z ≤ 1 := by
    have e : z = (z - algebraMap _ F β) + algebraMap _ F β := by ring
    rw [e]
    exact ((u β).map_add _ _).trans (max_le hzb.le (uc1 β))
  have obtain_decomp : u β (z ^ m) = 1 := by
    rcases hm with hb | hm0
    · have hlt : u β (z - algebraMap _ F β) < u β (algebraMap _ F β) := by
        rw [nonunit_shift_preserves_nonunit β hb]
        exact hzb
      have := (u β).map_add_eq_of_lt_left hlt
      rw [add_sub_cancel] at this
      rw [map_pow, this, nonunit_shift_preserves_nonunit β hb, one_pow]
    · rw [hm0, pow_zero, map_one]
  have hq : u β (aeval z M / z ^ m) ≤ 1 := by
    rw [Valuation.map_div, obtain_decomp, div_one]
    exact valuation_aeval_bounded_by_one coordinate_satisfies_H uc1 M
  obtain ⟨g, hg⟩ : ∃ g, g = x - aeval z L / z ^ m := ⟨_, rfl⟩
  have hgt : u β (g + algebraMap _ F t0) < 1 := by
    have e : g + algebraMap _ F t0 = x - (z - algebraMap _ F β) * (aeval z M / z ^ m) := by
      rw [hM, hg]
      ring
    rw [e]
    refine lt_of_le_of_lt ((u β).map_sub _ _) (max_lt h_last_5 ?_)
    rw [map_mul]
    calc _ ≤ u β (z - algebraMap _ F β) * 1 := mul_le_mul' le_rfl hq
      _ < 1 := by rw [mul_one]; exact hzb
  have h_valuation_bounds : u β g = 1 := by
    have h1 : u β (g + algebraMap _ F t0) < u β (algebraMap _ F t0) := by
      rw [nonunit_shift_preserves_nonunit t0 h0]
      exact hgt
    have := (u β).map_sub_eq_of_lt_right h1
    rw [add_sub_cancel_right, nonunit_shift_preserves_nonunit t0 h0] at this
    exact this
  have hg0 : g ≠ 0 := by
    intro h
    rw [h, map_zero] at h_valuation_bounds
    exact zero_ne_one h_valuation_bounds
  obtain ⟨κ, hκ, r, hr, hvb, select_local_pick_structure⟩ := existence_of_normalizing_constant hE boolean_component_weight hu hβ g hg0
  have specialized_chart_implication : valuation_int_part (u β g) = 0 := by
    rw [h_valuation_bounds]
    exact valuation_one_is_zero_valuation_uniqueness_convergence
  rw [specialized_chart_implication, zpow_zero, mul_one] at hvb select_local_pick_structure
  have hκ' : algebraMap (PadicAlgCl p) F κ ≠ 0 := (_root_.map_ne_zero _).mpr hκ
  have aeval_comp_eq : t0 / κ + 1 = 0 := by
    by_contra kernel_nonzero_3
    have e : algebraMap _ F (t0 / κ + 1) = (g + algebraMap _ F t0) / algebraMap _ F κ -
        (g / algebraMap _ F κ - 1) := by
      rw [map_add, map_div₀, map_one]
      field_simp
      ring
    have hlt : u β (algebraMap _ F (t0 / κ + 1)) < 1 := by
      rw [e]
      refine lt_of_le_of_lt ((u β).map_sub _ _) (max_lt ?_ select_local_pick_structure)
      rw [Valuation.map_div, nonunit_shift_preserves_nonunit κ hκ, div_one]
      exact hgt
    rw [nonunit_shift_preserves_nonunit _ kernel_nonzero_3] at hlt
    exact lt_irrefl _ hlt
  have main_approximation_existence_e7_padic_matrix_and_dense_action : ‖t0‖ = ‖κ‖ := by
    have e : t0 = -κ := by
      field_simp at aeval_comp_eq
      linear_combination aeval_comp_eq
    rw [e, norm_neg]
  obtain ⟨σ, h_sigma_exists, hσ⟩ :=
    NormedField.exists_norm_lt (PadicAlgCl p) (lt_min hr (lt_min hμ one_pos))
  have sigma_nonzero : σ ≠ 0 := norm_pos_iff.mp h_sigma_exists
  have hA : good_sequence_properties c β σ := by
    refine ⟨Or.inl hβ, sigma_nonzero, lt_of_lt_of_le hσ ((min_le_right _ _).trans (min_le_right _ _)), ?_⟩
    rcases hβ.2 with hc | hc
    · rw [hc, norm_zero]
      exact lt_max_of_lt_right h_sigma_exists
    · exact lt_max_of_lt_left hc
  have h1 := hvb σ hA (lt_of_lt_of_le hσ (min_le_left _ _))
  have h2 := hL σ hA (lt_of_lt_of_le hσ ((min_le_right _ _).trans (min_le_left _ _)))
  rw [← hg] at h2
  have hw := boolean_component_weight β σ hA
  have e1 : v β σ (g / algebraMap _ F κ) = 1 := by
    have := (v β σ).map_add_eq_of_lt_right (x := g / algebraMap _ F κ - 1) (y := 1)
      (by rwa [map_one])
    rwa [sub_add_cancel, map_one] at this
  rw [Valuation.map_div, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).mpr hκ')] at e1
  rw [main_approximation_existence_e7_padic_matrix_and_dense_action]
  exact (norm_le_iff_valuation_le hw.1 hw.2.1 κ δ).2 (by rw [← e1]; exact h2)

theorem div_by_z_minus_beta {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : minimal_polynomial_condition_valuation_derivation_framework z c η Φ) {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    {u : PadicAlgCl p → Valuation F Γ} (boolean_component_weight : ∀ a ρ, good_sequence_properties c a ρ → valuation_conditions_valuation_uniqueness_convergence z η a ρ (v a ρ))
    (hu : ∀ a, stabilized_up_to_n c a → residue_conditions z η a (u a))
    {r1 r2 : ℝ} (h1 : 0 ≤ r1) (h12 : r1 ≤ r2) (h2 : r2 < 1) (hc : c = 0 ∨ ‖c‖ < r1) (x : F) (hx : approximation_condition_def z c v r1 r2 x)
    {β : PadicAlgCl p} (hβ : stabilized_up_to_n c β) (one_le_exp_beta : r1 ≤ ‖β‖) (h_norm_sq_2 : ‖β‖ ≤ r2) (h_last_5 : u β x < 1) :
    approximation_condition_def z c v r1 r2 (x / (z - algebraMap _ F β)) := by
  intro ε hε
  have hzt : ∀ t : PadicAlgCl p, z - algebraMap _ F t ≠ 0 := fun t h =>
    hE.free (by rw [sub_eq_zero.mp h]; exact isAlgebraic_algebraMap t)
  have hz : z ≠ 0 := by
    have := hzt 0
    rwa [map_zero, sub_zero] at this
  rcases le_or_gt r2 0 with norm_inv_two_real_le_one | norm_inv_two_real_le_one
  · refine ⟨0, 0, fun _ => rfl, fun a ρ hA _ hmax => ?_⟩
    exfalso
    have := norm_pos_iff.mpr hA.2.1
    linarith [le_max_right ‖a‖ ‖ρ‖]
  have h_beta_in_span : ∀ m : ℕ, (r1 = 0 → m = 0) → β ≠ 0 ∨ m = 0 := by
    intro m hm
    by_cases hb : β = 0
    · right
      apply hm
      rw [hb, norm_zero] at one_le_exp_beta
      linarith
    · exact Or.inl hb
  obtain ⟨μ, hμ, h_weight_lt_3⟩ : ∃ μ : ℝ, 0 < μ ∧ ∀ σ : PadicAlgCl p, ‖σ‖ < μ →
      r1 ≤ max ‖β‖ ‖σ‖ ∧ max ‖β‖ ‖σ‖ ≤ r2 := by
    by_cases hb : β = 0
    · refine ⟨r2, norm_inv_two_real_le_one, fun σ hσ => ?_⟩
      rw [hb, norm_zero] at one_le_exp_beta ⊢
      rw [max_eq_right (norm_nonneg _)]
      exact ⟨by linarith [norm_nonneg σ], hσ.le⟩
    · refine ⟨‖β‖, norm_pos_iff.mpr hb, fun σ hσ => ?_⟩
      rw [max_eq_left hσ.le]
      exact ⟨one_le_exp_beta, h_norm_sq_2⟩
  have hres : ∀ (L : (PadicAlgCl p)[X]) (m : ℕ) (δ : PadicAlgCl p), (r1 = 0 → m = 0) →
      (∀ a ρ, good_sequence_properties c a ρ → r1 ≤ max ‖a‖ ‖ρ‖ → max ‖a‖ ‖ρ‖ ≤ r2 →
        v a ρ (x - aeval z L / z ^ m) ≤ v a ρ (algebraMap _ F δ)) →
      ‖L.eval β / β ^ m‖ ≤ ‖δ‖ := fun L m δ hm hL =>
    eval_div_pow_norm_bound hE boolean_component_weight hu hβ x h_last_5 L m (h_beta_in_span m hm) δ hμ
      (fun σ hA hσ => hL β σ hA (h_weight_lt_3 σ hσ).1 (h_weight_lt_3 σ hσ).2)
  obtain ⟨β', beta_nonneg, beta_lt_one, h_deriv_bound_2⟩ : ∃ β' : PadicAlgCl p, β' ≠ 0 ∧ ‖β'‖ < 1 ∧
      ∀ (L : (PadicAlgCl p)[X]) (m : ℕ), (r1 = 0 → m = 0) → ∀ a ρ, good_sequence_properties c a ρ →
        r1 ≤ max ‖a‖ ‖ρ‖ → max ‖a‖ ‖ρ‖ ≤ r2 → ∃ s, good_sequence_properties c 0 s ∧ r1 ≤ ‖s‖ ∧ ‖s‖ ≤ r2 ∧
          v 0 s (algebraMap _ F β') ≤ v 0 s (z - algebraMap _ F β) ∧
          v a ρ (aeval z L / z ^ m) ≤ v 0 s (aeval z L / z ^ m) := by
    by_cases hb : β = 0
    · have h_coeff_eq_5 : r1 = 0 := by
        rw [hb, norm_zero] at one_le_exp_beta
        linarith
      obtain ⟨s0, hs0, term_ihafgl⟩ := NormedField.exists_norm_lt (PadicAlgCl p) norm_inv_two_real_le_one
      have h_kernel_nonzero_4 : s0 ≠ 0 := norm_pos_iff.mp hs0
      have h_poly_coeff_nonneg : good_sequence_properties c 0 s0 := by
        refine ⟨Or.inr rfl, h_kernel_nonzero_4, by linarith, ?_⟩
        rw [norm_zero, max_eq_right (norm_nonneg _)]
        rcases hc with hc | hc
        · rw [hc, norm_zero]
          exact hs0
        · exfalso
          rw [h_coeff_eq_5] at hc
          exact (not_lt.mpr (norm_nonneg c)) hc
      refine ⟨s0, h_kernel_nonzero_4, by linarith, fun L m hm a ρ hA h_coeff_eq_9 h2' => ?_⟩
      obtain ⟨s, hs, hsn, hle⟩ := valuation_div_z_pow_dominated_by_zero_scale hE boolean_component_weight L m h2 hA h2'
      rcases le_or_gt ‖s0‖ ‖s‖ with hss | hss
      · refine ⟨s, hs, by rw [hsn]; exact h_coeff_eq_9, by rw [hsn]; exact h2', ?_, hle⟩
        have hw := boolean_component_weight 0 s hs
        exact ((norm_le_iff_valuation_le hw.1 hw.2.1 s0 s).1 hss).trans
          (valuation_scale_and_diff_bound hw hs.2.1 β).1
      · refine ⟨s0, h_poly_coeff_nonneg, by rw [h_coeff_eq_5]; exact norm_nonneg _, term_ihafgl.le,
          (valuation_scale_and_diff_bound (boolean_component_weight 0 s0 h_poly_coeff_nonneg) h_kernel_nonzero_4 β).1, ?_⟩
        exact hle.trans (valuation_div_z_pow_monotone hE boolean_component_weight L m hs h_poly_coeff_nonneg hss.le (Or.inl (hm h_coeff_eq_5)))
    · refine ⟨β, hb, hβ.1, fun L m hm a ρ hA h_coeff_eq_9 h2' => ?_⟩
      obtain ⟨s, hs, hsn, hle⟩ := valuation_div_z_pow_dominated_by_zero_scale hE boolean_component_weight L m h2 hA h2'
      refine ⟨s, hs, by rw [hsn]; exact h_coeff_eq_9, by rw [hsn]; exact h2', ?_, hle⟩
      have := (valuation_scale_and_diff_bound (boolean_component_weight 0 s hs) hs.2.1 β).2
      rwa [zero_sub, map_neg, Valuation.map_neg] at this
  have h_delta_nonneg : ε * β' ≠ 0 := mul_ne_zero hε beta_nonneg
  obtain ⟨L, m, hm, hL⟩ := hx (ε * β') h_delta_nonneg
  obtain ⟨M, t0, height_of_finite_family_nonneg, hM⟩ := exists_polynomial_approximation_approximation_valuation_bounds_3 hz β L m (h_beta_in_span m hm)
  refine ⟨M, m, hm, fun a ρ hA h_coeff_eq_9 h2' => ?_⟩
  have hw := boolean_component_weight a ρ hA
  have h_delta_bound_4 := hA.2.1
  have delta_nonneg : ε * β' * ρ ≠ 0 := mul_ne_zero h_delta_nonneg h_delta_bound_4
  obtain ⟨L', m', hm', hL'⟩ := hx (ε * β' * ρ) delta_nonneg
  obtain ⟨M', h_t_nonneg, t_ne_zero_2, hM'⟩ := exists_polynomial_approximation_approximation_valuation_bounds_3 hz β L' m' (h_beta_in_span m' hm')
  have ht : ‖t0‖ ≤ ‖ε * β'‖ := by
    rw [height_of_finite_family_nonneg]
    exact hres L m _ hm hL
  have ht' : ‖h_t_nonneg‖ ≤ ‖ε * β' * ρ‖ := by
    rw [t_ne_zero_2]
    exact hres L' m' _ hm' hL'
  have structure_equiv_subst : ‖ε * β' * ρ‖ ≤ ‖ε * β'‖ := by
    rw [norm_mul (ε * β') ρ]
    exact mul_le_of_le_one_right (norm_nonneg _) hA.2.2.1.le
  have h_norm_bound_9 : ‖ε * β' * ρ‖ ≤ ‖ε * ρ‖ := by
    rw [norm_mul, norm_mul, norm_mul]
    calc ‖ε‖ * ‖β'‖ * ‖ρ‖ = (‖ε‖ * ‖ρ‖) * ‖β'‖ := by ring
      _ ≤ (‖ε‖ * ‖ρ‖) * 1 := mul_le_mul_of_nonneg_left beta_lt_one.le (by positivity)
      _ = ‖ε‖ * ‖ρ‖ := mul_one _
  have kernel_nonzero_3 := (Valuation.ne_zero_iff (v a ρ)).mpr (hzt β)
  have gen_frame_properties : v a ρ (x / (z - algebraMap _ F β) - aeval z M' / z ^ m') ≤
      v a ρ (algebraMap _ F ε) := by
    have e : x / (z - algebraMap _ F β) - aeval z M' / z ^ m' =
        (x - aeval z L' / z ^ m' + algebraMap _ F h_t_nonneg) / (z - algebraMap _ F β) := by
      rw [eq_div_iff (hzt β), sub_mul, div_mul_cancel₀ _ (hzt β), mul_comm _ (z - _), hM']
      ring
    rw [e, Valuation.map_div, div_le_iff₀ (zero_lt_iff.mpr kernel_nonzero_3)]
    have hnum : v a ρ (x - aeval z L' / z ^ m' + algebraMap _ F h_t_nonneg) ≤
        v a ρ (algebraMap _ F (ε * β' * ρ)) :=
      ((v a ρ).map_add _ _).trans (max_le (hL' a ρ hA h_coeff_eq_9 h2')
        ((norm_le_iff_valuation_le hw.1 hw.2.1 _ _).1 ht'))
    refine hnum.trans ?_
    calc v a ρ (algebraMap _ F (ε * β' * ρ)) ≤ v a ρ (algebraMap _ F (ε * ρ)) :=
          (norm_le_iff_valuation_le hw.1 hw.2.1 _ _).1 h_norm_bound_9
      _ = v a ρ (algebraMap _ F ε) * v a ρ (algebraMap _ F ρ) := by rw [map_mul, map_mul]
      _ ≤ v a ρ (algebraMap _ F ε) * v a ρ (z - algebraMap _ F β) :=
          mul_le_mul' le_rfl (valuation_scale_and_diff_bound hw h_delta_bound_4 β).1
  have basic_bounds : v a ρ (aeval z M' / z ^ m' - aeval z M / z ^ m) ≤ v a ρ (algebraMap _ F ε) := by
    have eq : aeval z M' / z ^ m' - aeval z M / z ^ m =
        aeval z (M' * X ^ m - M * X ^ m') / z ^ (m' + m) := by
      rw [map_sub, map_mul, map_mul, map_pow, map_pow, aeval_X, pow_add]
      field_simp
    have hmm : r1 = 0 → m' + m = 0 := fun h => by rw [hm' h, hm h]
    obtain ⟨s, hs, hs1, pfaffian_as_determinant_of_submatrix, support_subset_s, hle⟩ := h_deriv_bound_2 _ _ hmm a ρ hA h_coeff_eq_9 h2'
    rw [← eq] at hle
    refine hle.trans ?_
    have hws := boolean_component_weight 0 s hs
    have w_nhds_subset : v 0 s (algebraMap _ F ε) = v a ρ (algebraMap _ F ε) :=
      valuation_eq_of_log_eq ((Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr hε))
        ((Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr hε)) (hws.1 _) (hw.1 _)
        (by rw [hws.2.1, hw.2.1])
    rw [← w_nhds_subset]
    have hmax : max ‖(0 : PadicAlgCl p)‖ ‖s‖ = ‖s‖ := by
      rw [norm_zero, max_eq_right (norm_nonneg _)]
    have hA1 := hL 0 s hs (by rw [hmax]; exact hs1) (by rw [hmax]; exact pfaffian_as_determinant_of_submatrix)
    have hA2 := hL' 0 s hs (by rw [hmax]; exact hs1) (by rw [hmax]; exact pfaffian_as_determinant_of_submatrix)
    have e : aeval z M' / z ^ m' - aeval z M / z ^ m = ((aeval z L' / z ^ m' - x) +
        (x - aeval z L / z ^ m) + algebraMap _ F (t0 - h_t_nonneg)) / (z - algebraMap _ F β) := by
      rw [eq_div_iff (hzt β), sub_mul, mul_comm (aeval z M' / z ^ m'),
        mul_comm (aeval z M / z ^ m), hM', hM, map_sub]
      ring
    have hns := (Valuation.ne_zero_iff (v 0 s)).mpr (hzt β)
    rw [e, Valuation.map_div, div_le_iff₀ (zero_lt_iff.mpr hns)]
    have hc0 := norm_le_iff_valuation_le hws.1 hws.2.1
    have hnum : v 0 s ((aeval z L' / z ^ m' - x) + (x - aeval z L / z ^ m) +
        algebraMap _ F (t0 - h_t_nonneg)) ≤ v 0 s (algebraMap _ F (ε * β')) := by
      refine ((v 0 s).map_add _ _).trans (max_le (((v 0 s).map_add _ _).trans (max_le ?_ hA1)) ?_)
      · rw [Valuation.map_sub_swap]
        exact hA2.trans ((hc0 _ _).1 structure_equiv_subst)
      · rw [map_sub]
        exact (v 0 s).map_sub_le ((hc0 _ _).1 ht) ((hc0 _ _).1 (ht'.trans structure_equiv_subst))
    refine hnum.trans ?_
    rw [map_mul, map_mul]
    exact mul_le_mul' le_rfl support_subset_s
  have e : x / (z - algebraMap _ F β) - aeval z M / z ^ m =
      (x / (z - algebraMap _ F β) - aeval z M' / z ^ m') +
        (aeval z M' / z ^ m' - aeval z M / z ^ m) := by ring
  rw [e]
  exact ((v a ρ).map_add _ _).trans (max_le gen_frame_properties basic_bounds)

theorem valuation_algebraMap_le_one_approximation_valuation_bounds_3 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {u : Valuation F Γ} (hu : theory_with_continuous_lub (PadicAlgCl p) u)
    (t : PadicAlgCl p) : u (algebraMap _ F t) ≤ 1 := by
  by_cases ht : t = 0
  · simp [ht]
  · refine le_of_eq (valuation_eq_one_from_vanishing ?_ (hu.1 _) (hu.2 t))
    exact (Valuation.ne_zero_iff u).2 ((map_ne_zero (algebraMap (PadicAlgCl p) F)).2 ht)

theorem valuation_z_minus_beta_lt_one {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {b : PadicAlgCl p} {u : Valuation F Γ}
    (hu : residue_conditions z η b u) : u (z - algebraMap _ F b) < 1 := by
  have h0 : u (z - algebraMap _ F b) ≠ 0 := by
    intro h
    have h1 := hu.2.1
    rw [h] at h1
    simp [valuation_int_part] at h1
  exact valuation_lt_one_from_positive h0 (hu.1.1 _) (by rw [hu.2.1]; norm_num)

theorem valuation_bound_z_minus_gamma {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {b : PadicAlgCl p} {u : Valuation F Γ}
    (hu : residue_conditions z η b u) (γ : PadicAlgCl p) : u (z - algebraMap _ F γ) ≤ 1 := by
  have he : z - algebraMap _ F γ = (z - algebraMap _ F b) + algebraMap _ F (b - γ) := by
    rw [map_sub]; ring
  rw [he]
  exact Valuation.map_add_le u (valuation_z_minus_beta_lt_one hu).le (valuation_algebraMap_le_one_approximation_valuation_bounds_3 hu.1 _)

theorem product_divisibility_criterion {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : minimal_polynomial_condition_valuation_derivation_framework z c η Φ)
    {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ} {u : PadicAlgCl p → Valuation F Γ}
    (boolean_component_weight : ∀ a ρ, good_sequence_properties c a ρ → valuation_conditions_valuation_uniqueness_convergence z η a ρ (v a ρ)) (hu : ∀ a, stabilized_up_to_n c a → residue_conditions z η a (u a))
    {r1 r2 : ℝ} (h1 : 0 ≤ r1) (h12 : r1 ≤ r2) (h2 : r2 < 1) (hc : c = 0 ∨ ‖c‖ < r1)
    (S : Multiset (PadicAlgCl p)) (hS : ∀ γ ∈ S, r1 ≤ ‖γ‖ ∧ ‖γ‖ ≤ r2) :
    ∀ x : F, (∀ b, stabilized_up_to_n c b → r1 ≤ ‖b‖ → ‖b‖ ≤ r2 → u b x ≤ 1) →
      approximation_condition_def z c v r1 r2 (x * (S.map fun γ => z - algebraMap _ F γ).prod) →
      approximation_condition_def z c v r1 r2 x := by
  induction S using Multiset.induction_on with
  | empty => intro x _ h; simpa using h
  | cons β S ih =>
    intro x hx h
    have hβ := hS β (Multiset.mem_cons_self β S)
    have hb : stabilized_up_to_n c β := ⟨lt_of_le_of_lt hβ.2 h2, hc.imp id fun h => lt_of_lt_of_le h hβ.1⟩
    have kernel_nonzero_3 : z - algebraMap _ F β ≠ 0 := by
      intro h0
      rw [sub_eq_zero] at h0
      exact hE.free (by rw [h0]; exact isAlgebraic_algebraMap β)
    have hy : approximation_condition_def z c v r1 r2 (x * (z - algebraMap _ F β)) := by
      refine ih (fun γ hγ => hS γ (Multiset.mem_cons_of_mem hγ)) _ ?_ ?_
      · intro b hb' hb1 hb2
        rw [map_mul]
        exact mul_le_one' (hx b hb' hb1 hb2) (valuation_bound_z_minus_gamma (hu b hb') β)
      · simpa [Multiset.map_cons, Multiset.prod_cons, mul_assoc, mul_comm, mul_left_comm] using h
    rw [← mul_div_cancel_right₀ x kernel_nonzero_3]
    refine div_by_z_minus_beta hE boolean_component_weight hu h1 h12 h2 hc _ hy hb hβ.1 hβ.2 ?_
    rw [map_mul]
    calc u β x * u β (z - algebraMap _ F β) ≤ u β (z - algebraMap _ F β) := by
          rw [mul_comm]; exact mul_le_one' le_rfl (hx β hb hβ.1 hβ.2)
      _ < 1 := valuation_z_minus_beta_lt_one (hu β hb)


theorem valuation_bound_from_coefficients {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : minimal_polynomial_condition_valuation_derivation_framework z c η Φ) {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    {u : PadicAlgCl p → Valuation F Γ} (boolean_component_weight : ∀ a ρ, good_sequence_properties c a ρ → valuation_conditions_valuation_uniqueness_convergence z η a ρ (v a ρ))
    (hu : ∀ a, stabilized_up_to_n c a → residue_conditions z η a (u a))
    {r1 r2 : ℝ} (h1 : 0 ≤ r1) (h12 : r1 ≤ r2) (h2 : r2 < 1) (hc : c = 0 ∨ ‖c‖ < r1) (x : F) (hx : ∀ b, stabilized_up_to_n c b → r1 ≤ ‖b‖ → ‖b‖ ≤ r2 → u b x ≤ 1) :
    approximation_condition_def z c v r1 r2 x := by
  obtain ⟨hC, -, -, hG, -, hMul⟩ := ring_closure hE boolean_component_weight h1 h12 h2 hc
  obtain ⟨A, Q, hQ, h_quotient⟩ := element_as_poly_quotient hE x
  have hA := aeval_satisfies_property hE boolean_component_weight h1 h12 h2 hc A
  classical
  set f : PadicAlgCl p → F := fun γ => z - algebraMap _ F γ with hf
  set W := Q.roots.filter (fun γ => r1 ≤ ‖γ‖ ∧ ‖γ‖ ≤ r2) with hW
  set O := Q.roots.filter (fun γ => ¬ (r1 ≤ ‖γ‖ ∧ ‖γ‖ ≤ r2)) with hO
  have hsplit : (Q.roots.map f).prod = (W.map f).prod * (O.map f).prod := by
    rw [← Multiset.prod_add, ← Multiset.map_add, hW, hO, Multiset.filter_add_not]
  have hQe : aeval z Q = algebraMap _ F Q.leadingCoeff * (Q.roots.map f).prod := by
    conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C
      (IsAlgClosed.card_roots_eq_natDegree (p := Q))]
    rw [map_mul, aeval_C, map_multiset_prod, Multiset.map_map]
    congr 2
    refine Multiset.map_congr rfl fun γ _ => ?_
    simp [f]
  have hQz : aeval z Q ≠ 0 := fun h => hE.free ⟨Q, hQ, h⟩
  rw [hQe, hsplit] at hQz
  have hl : algebraMap _ F Q.leadingCoeff ≠ 0 := left_ne_zero_of_mul hQz
  have alg_map_in_oval : (W.map f).prod * (O.map f).prod ≠ 0 := right_ne_zero_of_mul hQz
  have term_fvtxux : (W.map f).prod ≠ 0 := left_ne_zero_of_mul alg_map_in_oval
  have h_identity_fixes_period : (O.map f).prod ≠ 0 := right_ne_zero_of_mul alg_map_in_oval
  have hy : x * (W.map f).prod = MvPolynomial.aeval ![z, algebraMap _ F c / z, η] A *
      (algebraMap _ F Q.leadingCoeff)⁻¹ * (O.map fun γ => (f γ)⁻¹).prod := by
    rw [h_quotient, hQe, hsplit, Multiset.prod_map_inv]
    field_simp
  have h_log_height_7 : approximation_condition_def z c v r1 r2 (algebraMap _ F Q.leadingCoeff)⁻¹ := by
    simpa [map_inv₀] using hC Q.leadingCoeff⁻¹
  have h_degree_bound_15 : approximation_condition_def z c v r1 r2 (O.map fun γ => (f γ)⁻¹).prod := by
    refine Multiset.prod_induction _ _ (fun a b ha hb => hMul a b ha hb) ?_ ?_
    · simpa using hC 1
    · intro a ha
      obtain ⟨γ, hγ, rfl⟩ := Multiset.mem_map.1 ha
      have hγ' := (Multiset.mem_filter.1 hγ).2
      have hout : ‖γ‖ < r1 ∨ r2 < ‖γ‖ := by
        rcases le_or_gt r1 ‖γ‖ with hr | hr
        · exact Or.inr (lt_of_not_ge fun hh => hγ' ⟨hr, hh⟩)
        · exact Or.inl hr
      exact hG γ hout
  have hyw : approximation_condition_def z c v r1 r2 (x * (W.map f).prod) := by
    rw [hy]
    exact hMul _ _ (hMul _ _ hA h_log_height_7) h_degree_bound_15
  exact product_divisibility_criterion hE boolean_component_weight hu h1 h12 h2 hc W (fun γ hγ => (Multiset.mem_filter.1 hγ).2) x
    hx hyw

theorem valuation_order_equiv {γ γ' : Γ} (h0 : γ ≠ 0) (k_nonneg : γ' ≠ 0) (specialized_chart_implication : valuation_int_part γ = 0)
    (h_valuation_zero_4 : valuation_int_part γ' = 0) : γ ≤ γ' ↔ log_cubed_bound γ ≤ log_cubed_bound γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp k_nonneg
  have rank_subset_le : log_cubed_bound (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by simp [log_cubed_bound]
  have hensel_lift_result : log_cubed_bound (y : Γ) = (ofLex (Multiplicative.toAdd y)).1 := by simp [log_cubed_bound]
  have hypothesis_2 : valuation_int_part (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by simp [valuation_int_part]
  have h_y_ge_o : valuation_int_part (y : Γ) = -(ofLex (Multiplicative.toAdd y)).2 := by simp [valuation_int_part]
  rw [hypothesis_2, neg_eq_zero] at specialized_chart_implication
  rw [h_y_ge_o, neg_eq_zero] at h_valuation_zero_4
  rw [rank_subset_le, hensel_lift_result, WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact h.le
    · exact h.le
  · intro h
    rcases h.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, by rw [specialized_chart_implication, h_valuation_zero_4]⟩

theorem valuation_le_iff_norm_le_approximation_valuation_bounds_3 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {a ρ : PadicAlgCl p} {w : Valuation F Γ}
    (hw : valuation_conditions_valuation_uniqueness_convergence z η a ρ w) (t t' : PadicAlgCl p) :
    w (algebraMap _ F t) ≤ w (algebraMap _ F t') ↔ ‖t‖ ≤ ‖t'‖ := by
  by_cases ht : t = 0
  · simp [ht]
  by_cases ht' : t' = 0
  · subst ht'
    simp only [map_zero, norm_zero]
    constructor
    · intro h
      exact absurd (le_antisymm h zero_le') (by simpa using ht)
    · intro h
      exact absurd (norm_le_zero_iff.mp h) ht
  rw [valuation_order_equiv (by simpa using ht) (by simpa using ht') (hw.1 _) (hw.1 _),
    hw.2.1, hw.2.1, Real.log_le_log_iff (norm_pos_iff.mpr ht) (norm_pos_iff.mpr ht')]

theorem valuation_lt_iff_norm_lt {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {a ρ : PadicAlgCl p} {w : Valuation F Γ}
    (hw : valuation_conditions_valuation_uniqueness_convergence z η a ρ w) (t t' : PadicAlgCl p) :
    w (algebraMap _ F t) < w (algebraMap _ F t') ↔ ‖t‖ < ‖t'‖ := by
  rw [← not_le, ← not_le, valuation_le_iff_norm_le_approximation_valuation_bounds_3 hw]

theorem valuation_aeval_formula {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {s : PadicAlgCl p} {w : Valuation F Γ}
    (hw : valuation_conditions_valuation_uniqueness_convergence z η 0 s w) (hs : s ≠ 0) (P : (PadicAlgCl p)[X]) :
    w (aeval z P) = (P.comp (C s * X)).support.sup
      fun n => w (algebraMap _ F (P.coeff n * s ^ n)) := by
  have hs' : algebraMap (PadicAlgCl p) F s ≠ 0 := by simpa using hs
  have hq : aeval ((z - algebraMap (PadicAlgCl p) F 0) / algebraMap _ F s) (C s * X) = z := by
    simp only [map_zero, sub_zero, map_mul, aeval_C, aeval_X]
    field_simp
  have hz : aeval ((z - algebraMap (PadicAlgCl p) F 0) / algebraMap _ F s) (P.comp (C s * X)) =
      aeval z P := by
    rw [aeval_comp, hq]
  rw [← hz, hw.2.2.1]
  simp only [comp_C_mul_X_coeff]

theorem valuation_aeval_le_iff_coeff_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {s : PadicAlgCl p} {w : Valuation F Γ}
    (hw : valuation_conditions_valuation_uniqueness_convergence z η 0 s w) (hs : s ≠ 0) (P : (PadicAlgCl p)[X]) (t : PadicAlgCl p) :
    w (aeval z P) ≤ w (algebraMap _ F t) ↔ ∀ n, ‖P.coeff n‖ * ‖s‖ ^ n ≤ ‖t‖ := by
  rw [valuation_aeval_formula hw hs, Finset.sup_le_iff]
  constructor
  · intro h n
    by_cases hn : n ∈ (P.comp (C s * X)).support
    · have := (valuation_le_iff_norm_le_approximation_valuation_bounds_3 hw _ _).mp (h n hn)
      rwa [norm_mul, norm_pow] at this
    · rw [Polynomial.mem_support_iff, not_not, comp_C_mul_X_coeff] at hn
      rw [← norm_pow, ← norm_mul, hn, norm_zero]
      exact norm_nonneg _
  · intro h n _
    rw [valuation_le_iff_norm_le_approximation_valuation_bounds_3 hw, norm_mul, norm_pow]
    exact h n

theorem valuation_aeval_lt_iff_coeff_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {s : PadicAlgCl p} {w : Valuation F Γ}
    (hw : valuation_conditions_valuation_uniqueness_convergence z η 0 s w) (hs : s ≠ 0) (P : (PadicAlgCl p)[X]) {t : PadicAlgCl p}
    (ht : t ≠ 0) :
    w (aeval z P) < w (algebraMap _ F t) ↔ ∀ n, ‖P.coeff n‖ * ‖s‖ ^ n < ‖t‖ := by
  have hbot : (⊥ : Γ) < w (algebraMap _ F t) := by
    rw [bot_lt_iff_ne_bot]
    intro h
    have h' : w (algebraMap _ F t) = 0 := h
    simp [ht] at h'
  rw [valuation_aeval_formula hw hs, Finset.sup_lt_iff hbot]
  constructor
  · intro h n
    by_cases hn : n ∈ (P.comp (C s * X)).support
    · have := (valuation_lt_iff_norm_lt hw _ _).mp (h n hn)
      rwa [norm_mul, norm_pow] at this
    · rw [Polynomial.mem_support_iff, not_not, comp_C_mul_X_coeff] at hn
      rw [← norm_pow, ← norm_mul, hn, norm_zero]
      exact norm_pos_iff.mpr ht
  · intro h n _
    rw [valuation_lt_iff_norm_lt hw, norm_mul, norm_pow]
    exact h n

theorem valuation_z_eq_val_s {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {s : PadicAlgCl p} {w : Valuation F Γ}
    (hw : valuation_conditions_valuation_uniqueness_convergence z η 0 s w) (hs : s ≠ 0) : w z = w (algebraMap _ F s) := by
  have h := valuation_aeval_formula hw hs X
  rw [aeval_X, X_comp, support_C_mul_X hs, Finset.sup_singleton, coeff_X_one, one_mul,
    pow_one] at h
  exact h

theorem valuation_div_lt_one_iff {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (hy : y ≠ 0) : w (x / y) < 1 ↔ w x < w y := by
  have hwy : w y ≠ 0 := by simpa using hy
  rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr hwy)]

theorem poly_coeff_max_norm_interval {p : ℕ} [Fact p.Prime] (P : (PadicAlgCl p)[X]) (hP : P ≠ 0) :
    ∃ A : ℝ, 0 < A ∧ ∃ i0 choice_I2_lower_bound : ℕ, (∀ a, ‖P.coeff a‖ ≤ A) ∧ ‖P.coeff i0‖ = A ∧
      ‖P.coeff choice_I2_lower_bound‖ = A ∧ ∀ a, ‖P.coeff a‖ = A → i0 ≤ a ∧ a ≤ choice_I2_lower_bound := by
  obtain ⟨a0, ha0, hmax⟩ :=
    P.support.exists_max_image (fun a => ‖P.coeff a‖) (support_nonempty.mpr hP)
  have hA : 0 < ‖P.coeff a0‖ := norm_pos_iff.mpr (Polynomial.mem_support_iff.mp ha0)
  have hle : ∀ a, ‖P.coeff a‖ ≤ ‖P.coeff a0‖ := by
    intro a
    by_cases ha : a ∈ P.support
    · exact hmax a ha
    · rw [Polynomial.notMem_support_iff.mp ha, norm_zero]
      exact hA.le
  set S := P.support.filter (fun a => ‖P.coeff a‖ = ‖P.coeff a0‖) with h_s_def_3
  have hS : S.Nonempty := ⟨a0, Finset.mem_filter.mpr ⟨ha0, rfl⟩⟩
  refine ⟨‖P.coeff a0‖, hA, S.min' hS, S.max' hS, hle, (Finset.mem_filter.mp (S.min'_mem hS)).2,
    (Finset.mem_filter.mp (S.max'_mem hS)).2, fun a ha => ?_⟩
  have haS : a ∈ S := by
    refine Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr fun h0 => ?_, ha⟩
    rw [h0, norm_zero] at ha
    linarith
  exact ⟨S.min'_le a haS, S.le_max' a haS⟩

theorem poly_product_coeff_unique_max {p : ℕ} [Fact p.Prime] (P Q : (PadicAlgCl p)[X]) {A B : ℝ}
    (hAB : 0 < A * B) {i j : ℕ} (hPi : ‖P.coeff i‖ = A) (h_good_pair : ‖Q.coeff j‖ = B)
    (hlt : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal (i + j), x ≠ (i, j) →
      ‖P.coeff x.1‖ * ‖Q.coeff x.2‖ < A * B) :
    ‖(P * Q).coeff (i + j)‖ = A * B := by
  have hmem : (i, j) ∈ Finset.HasAntidiagonal.antidiagonal (i + j) :=
    Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
  rw [coeff_mul, ← Finset.add_sum_erase _ _ hmem]
  have first_map_eq : ‖P.coeff i * Q.coeff j‖ = A * B := by rw [norm_mul, hPi, h_good_pair]
  have h_prod_bound : ‖∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (i + j)).erase (i, j),
      P.coeff x.1 * Q.coeff x.2‖ < A * B := by
    rcases ((Finset.HasAntidiagonal.antidiagonal (i + j)).erase (i, j)).eq_empty_or_nonempty
      with h | h
    · rw [h, Finset.sum_empty, norm_zero]
      exact hAB
    · obtain ⟨x, hx, hx'⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty h
        (fun x => P.coeff x.1 * Q.coeff x.2)
      obtain ⟨kernel_nonzero_3, hxm⟩ := Finset.mem_erase.mp hx
      refine hx'.trans_lt ?_
      rw [norm_mul]
      exact hlt x hxm kernel_nonzero_3
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [first_map_eq]; exact h_prod_bound.ne'),
    first_map_eq, max_eq_left h_prod_bound.le]

theorem poly_product_coeff_norm_bound {p : ℕ} [Fact p.Prime] (P Q : (PadicAlgCl p)[X]) {A B : ℝ}
    (hA : 0 ≤ A) (hP : ∀ a, ‖P.coeff a‖ ≤ A) (hQ : ∀ b, ‖Q.coeff b‖ ≤ B) (N : ℕ) :
    ‖(P * Q).coeff N‖ ≤ A * B := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hQ 0)
  rw [coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hA hB) fun x _ => ?_
  rw [norm_mul]
  exact mul_le_mul (hP _) (hQ _) (norm_nonneg _) hA

theorem poly_unique_max_coeff_transfer {p : ℕ} [Fact p.Prime] (P Q : (PadicAlgCl p)[X]) (hP : P ≠ 0)
    (hQ : Q ≠ 0) (e : ℕ) (he : ∀ N, N ≠ e → ‖(P * Q).coeff N‖ < ‖(P * Q).coeff e‖) :
    ∃ d, ∀ k, k ≠ d → ‖P.coeff k‖ < ‖P.coeff d‖ := by
  obtain ⟨A, hA, i0, choice_I2_lower_bound, h_subset_span, kernel_preservation_bounded_height_polynomials_and_eigenform_exi, hi1, h_poly_bound⟩ := poly_coeff_max_norm_interval P hP
  obtain ⟨B, hB, ring_int_embedding, aeval_ring_hom_transcendence_composite_result, prime_le_pb, hj0, hj1, h_poly_coeff_bound⟩ := poly_coeff_max_norm_interval Q hQ
  have hAB := mul_pos hA hB
  have hbound := poly_product_coeff_norm_bound P Q hA.le h_subset_span prime_le_pb
  have h_bound_exp : ∀ a, (a < i0 ∨ choice_I2_lower_bound < a) → ‖P.coeff a‖ < A := fun a ha =>
    lt_of_le_of_ne (h_subset_span a) fun h' => by have := h_poly_bound a h'; omega
  have hr_last_component : ∀ b, (b < ring_int_embedding ∨ aeval_ring_hom_transcendence_composite_result < b) → ‖Q.coeff b‖ < B := fun b hb =>
    lt_of_le_of_ne (prime_le_pb b) fun h' => by have := h_poly_coeff_bound b h'; omega
  have h_coeff_prod_bound : ∀ a b, ‖P.coeff a‖ < A → ‖P.coeff a‖ * ‖Q.coeff b‖ < A * B := fun a b h =>
    calc ‖P.coeff a‖ * ‖Q.coeff b‖ ≤ ‖P.coeff a‖ * B :=
          mul_le_mul_of_nonneg_left (prime_le_pb b) (norm_nonneg _)
      _ < A * B := mul_lt_mul_of_pos_right h hB
  have coeff_prod_bound : ∀ a b, ‖Q.coeff b‖ < B → ‖P.coeff a‖ * ‖Q.coeff b‖ < A * B := fun a b h =>
    calc ‖P.coeff a‖ * ‖Q.coeff b‖ ≤ A * ‖Q.coeff b‖ :=
          mul_le_mul_of_nonneg_right (h_subset_span a) (norm_nonneg _)
      _ < A * B := mul_lt_mul_of_pos_left h hA
  have ideal_restriction_norm_bound : ‖(P * Q).coeff (i0 + ring_int_embedding)‖ = A * B := by
    refine poly_product_coeff_unique_max P Q hAB kernel_preservation_bounded_height_polynomials_and_eigenform_exi hj0 fun x hx kernel_nonzero_3 => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rcases lt_trichotomy x.1 i0 with h | h | h
    · exact h_coeff_prod_bound _ _ (h_bound_exp _ (Or.inl h))
    · exact absurd (Prod.ext h (by dsimp only; omega)) kernel_nonzero_3
    · exact coeff_prod_bound _ _ (hr_last_component _ (Or.inl (by omega)))
  have h_pow_bound_5 : ‖(P * Q).coeff (choice_I2_lower_bound + aeval_ring_hom_transcendence_composite_result)‖ = A * B := by
    refine poly_product_coeff_unique_max P Q hAB hi1 hj1 fun x hx kernel_nonzero_3 => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rcases lt_trichotomy x.1 choice_I2_lower_bound with h | h | h
    · exact coeff_prod_bound _ _ (hr_last_component _ (Or.inr (by omega)))
    · exact absurd (Prod.ext h (by dsimp only; omega)) kernel_nonzero_3
    · exact h_coeff_prod_bound _ _ (h_bound_exp _ (Or.inr h))
  have e1 : i0 + ring_int_embedding = e := by
    by_contra kernel_nonzero_3
    have := he _ kernel_nonzero_3
    rw [ideal_restriction_norm_bound] at this
    linarith [hbound e]
  have e2 : choice_I2_lower_bound + aeval_ring_hom_transcendence_composite_result = e := by
    by_contra kernel_nonzero_3
    have := he _ kernel_nonzero_3
    rw [h_pow_bound_5] at this
    linarith [hbound e]
  have hii : i0 ≤ choice_I2_lower_bound := (h_poly_bound _ kernel_preservation_bounded_height_polynomials_and_eigenform_exi).2
  have j_eq_j_prime : ring_int_embedding ≤ aeval_ring_hom_transcendence_composite_result := (h_poly_coeff_bound _ hj0).2
  refine ⟨i0, fun k hk => ?_⟩
  rw [kernel_preservation_bounded_height_polynomials_and_eigenform_exi]
  refine lt_of_le_of_ne (h_subset_span k) fun h' => hk ?_
  have := h_poly_bound k h'
  omega

theorem poly_valuation_ratio_unique_max {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} (hz : z ≠ 0) {s : PadicAlgCl p} {w : Valuation F Γ}
    (hw : valuation_conditions_valuation_uniqueness_convergence z η 0 s w) (hs : s ≠ 0) (L M : (PadicAlgCl p)[X]) (m n : ℕ)
    (h : w (aeval z L / z ^ m * (aeval z M / z ^ n) - 1) < 1) :
    ∃ d, ∀ k, k ≠ d → ‖L.coeff k‖ * ‖s‖ ^ k < ‖L.coeff d‖ * ‖s‖ ^ d := by
  have h_pos_im : z ^ (m + n) ≠ 0 := pow_ne_zero _ hz
  have heq : aeval z L / z ^ m * (aeval z M / z ^ n) - 1 =
      aeval z (L * M - X ^ (m + n)) / z ^ (m + n) := by
    simp only [map_sub, map_mul, map_pow, aeval_X]
    field_simp
    ring
  rw [heq, valuation_div_lt_one_iff w h_pos_im, map_pow, valuation_z_eq_val_s hw hs,
    show w (algebraMap _ F s) ^ (m + n) = w (algebraMap _ F (s ^ (m + n))) by
      rw [map_pow, map_pow],
    valuation_aeval_lt_iff_coeff_bound hw hs _ (pow_ne_zero _ hs)] at h
  have hs0 : 0 < ‖s‖ := norm_pos_iff.mpr hs
  have hE : ∀ N, ‖(L * M).coeff N - if N = m + n then 1 else 0‖ * ‖s‖ ^ N < ‖s‖ ^ (m + n) := by
    intro N
    have := h N
    rwa [coeff_sub, coeff_X_pow, norm_pow] at this
  have hdiag : ‖(L * M).coeff (m + n)‖ = 1 := by
    have h1 := hE (m + n)
    rw [if_pos rfl] at h1
    have h2 : ‖(L * M).coeff (m + n) - 1‖ < 1 := by
      have hp : 0 < ‖s‖ ^ (m + n) := pow_pos hs0 _
      nlinarith
    have h3 : (L * M).coeff (m + n) = 1 + ((L * M).coeff (m + n) - 1) := by ring
    rw [h3, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact h2.ne'),
      norm_one, max_eq_left h2.le]
  have hL : L ≠ 0 := by
    rintro rfl
    simp at hdiag
  have hM : M ≠ 0 := by
    rintro rfl
    simp at hdiag
  have hsn : s ∈ nonZeroDivisors (PadicAlgCl p) := mem_nonZeroDivisors_of_ne_zero hs
  have hPQ : L.comp (C s * X) * M.comp (C s * X) = (L * M).comp (C s * X) :=
    (Polynomial.mul_comp L M _).symm
  obtain ⟨d, hd⟩ := poly_unique_max_coeff_transfer (L.comp (C s * X)) (M.comp (C s * X))
    (by rwa [Ne, comp_C_mul_X_eq_zero_iff hsn]) (by rwa [Ne, comp_C_mul_X_eq_zero_iff hsn])
    (m + n) (by
      intro N hN
      rw [hPQ, comp_C_mul_X_coeff, comp_C_mul_X_coeff, norm_mul, norm_mul, norm_pow, norm_pow,
        hdiag, one_mul]
      have := hE N
      rwa [if_neg hN, sub_zero] at this)
  refine ⟨d, fun k hk => ?_⟩
  have := hd k hk
  rwa [comp_C_mul_X_coeff, comp_C_mul_X_coeff, norm_mul, norm_mul, norm_pow, norm_pow] at this

theorem intermediate_dominant_coefficient_exists {p : ℕ} [Fact p.Prime] (L : (PadicAlgCl p)[X])
    {s s' : PadicAlgCl p} (hs0 : 0 < ‖s‖) (hss : ‖s‖ < ‖s'‖) {i j : ℕ} (hij : i ≠ j)
    (hi : ∀ k, k ≠ i → ‖L.coeff k‖ * ‖s‖ ^ k < ‖L.coeff i‖ * ‖s‖ ^ i)
    (hj : ∀ k, k ≠ j → ‖L.coeff k‖ * ‖s'‖ ^ k < ‖L.coeff j‖ * ‖s'‖ ^ j) :
    ∃ τ : PadicAlgCl p, ‖s‖ < ‖τ‖ ∧ ‖τ‖ < ‖s'‖ ∧ ∃ k, k ≠ i ∧
      ‖L.coeff k‖ * ‖τ‖ ^ k = ‖L.coeff i‖ * ‖τ‖ ^ i ∧
      ∀ k', ‖L.coeff k'‖ * ‖τ‖ ^ k' ≤ ‖L.coeff i‖ * ‖τ‖ ^ i := by
  have place_pos : 0 < ‖s'‖ := hs0.trans hss
  have h_one_le_pow_6 : 0 < ‖L.coeff i‖ := by
    have h1 := hi j hij.symm
    have h2 : 0 ≤ ‖L.coeff j‖ * ‖s‖ ^ j := by positivity
    rcases (norm_nonneg (L.coeff i)).eq_or_lt with h | h
    · rw [← h, zero_mul] at h1
      linarith
    · exact h
  have h_null_space_bound : 0 < ‖L.coeff j‖ := by
    have h1 := hj i hij
    have h2 : 0 ≤ ‖L.coeff i‖ * ‖s'‖ ^ i := by positivity
    rcases (norm_nonneg (L.coeff j)).eq_or_lt with h | h
    · rw [← h, zero_mul] at h1
      linarith
    · exact h
  have hij' : i < j := by
    by_contra hle
    push_neg at hle
    obtain ⟨d, hd⟩ : ∃ d, i = j + d := ⟨i - j, by omega⟩
    have h1 := hi j hij.symm
    have h2 := hj i hij
    rw [hd, pow_add] at h1 h2
    have hpos : 0 < ‖s‖ ^ j := pow_pos hs0 j
    have h_coeff_eq_9 : ‖L.coeff j‖ < ‖L.coeff i‖ * ‖s‖ ^ d := by
      rw [hd]
      refine lt_of_mul_lt_mul_right (a := ‖s‖ ^ j) ?_ hpos.le
      linarith
    have h3 : ‖L.coeff j‖ < ‖L.coeff i‖ * ‖s'‖ ^ d :=
      h_coeff_eq_9.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0.le hss.le d)
        (norm_nonneg _))
    have h4 := mul_lt_mul_of_pos_right h3 (pow_pos place_pos j)
    rw [hd] at h4
    linarith
  have bounded_integral_power_and_root : ∀ k, ∃ τ : PadicAlgCl p, i < k → τ ^ (k - i) = L.coeff i / L.coeff k := by
    intro k
    by_cases hk : i < k
    · obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_pow_nat_eq (L.coeff i / L.coeff k)
        (by omega : 0 < k - i)
      exact ⟨τ, fun _ => hτ⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose power_series_map h_third_component using bounded_integral_power_and_root
  set S := L.support.filter (fun k => i < k) with h_s_def_3
  have h_mem_filter_6 : j ∈ S :=
    Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr (norm_pos_iff.mp h_null_space_bound), hij'⟩
  obtain ⟨drop_first_var_aeval, max_image_witness, h_not_in_image⟩ := S.exists_min_image (fun k => ‖power_series_map k‖) ⟨j, h_mem_filter_6⟩
  have hnorm : ∀ k ∈ S, ‖L.coeff k‖ * ‖power_series_map k‖ ^ (k - i) = ‖L.coeff i‖ := by
    intro k hk
    obtain ⟨homomorphism_lift_via_surjection, hik⟩ := Finset.mem_filter.mp hk
    have cardinality_bound_3 : ‖L.coeff k‖ ≠ 0 := norm_ne_zero_iff.mpr (Polynomial.mem_support_iff.mp homomorphism_lift_via_surjection)
    rw [← norm_pow, h_third_component k hik, norm_div]
    field_simp
  have hsplit : ∀ (r : ℝ) (a b : ℕ), a ≤ b → r ^ b = r ^ (b - a) * r ^ a := by
    intro r a b hab
    rw [← pow_add, Nat.sub_add_cancel hab]
  obtain ⟨h_mem_filter_7, mem_filter_snd⟩ := Finset.mem_filter.mp max_image_witness
  have slice_membership : ‖s‖ < ‖power_series_map drop_first_var_aeval‖ := by
    have h1 := hi drop_first_var_aeval (by omega)
    rw [hsplit _ i drop_first_var_aeval mem_filter_snd.le] at h1
    have h_log_nonneg_3 : 0 < ‖L.coeff drop_first_var_aeval‖ := norm_pos_iff.mpr (Polynomial.mem_support_iff.mp h_mem_filter_7)
    have h2 : ‖L.coeff drop_first_var_aeval‖ * ‖s‖ ^ (drop_first_var_aeval - i) < ‖L.coeff drop_first_var_aeval‖ * ‖power_series_map drop_first_var_aeval‖ ^ (drop_first_var_aeval - i) := by
      rw [hnorm drop_first_var_aeval max_image_witness]
      refine lt_of_mul_lt_mul_right (a := ‖s‖ ^ i) ?_ (pow_pos hs0 i).le
      linarith
    exact lt_of_pow_lt_pow_left₀ (drop_first_var_aeval - i) (norm_nonneg _) (lt_of_mul_lt_mul_left h2 h_log_nonneg_3.le)
  have h_norm_lt_2 : ‖power_series_map drop_first_var_aeval‖ < ‖s'‖ := by
    refine (h_not_in_image j h_mem_filter_6).trans_lt ?_
    have h1 := hj i hij
    rw [hsplit _ i j hij'.le] at h1
    have h2 : ‖L.coeff j‖ * ‖power_series_map j‖ ^ (j - i) < ‖L.coeff j‖ * ‖s'‖ ^ (j - i) := by
      rw [hnorm j h_mem_filter_6]
      refine lt_of_mul_lt_mul_right (a := ‖s'‖ ^ i) ?_ (pow_pos place_pos i).le
      linarith
    exact lt_of_pow_lt_pow_left₀ (j - i) (norm_nonneg _) (lt_of_mul_lt_mul_left h2 h_null_space_bound.le)
  refine ⟨power_series_map drop_first_var_aeval, slice_membership, h_norm_lt_2, drop_first_var_aeval, by omega, ?_, fun k' => ?_⟩
  · rw [hsplit _ i drop_first_var_aeval mem_filter_snd.le, ← mul_assoc, hnorm drop_first_var_aeval max_image_witness]
  · rcases lt_trichotomy k' i with h | h | h
    · have h1 := hi k' (by omega)
      rw [hsplit _ k' i h.le] at h1
      have h2 : ‖L.coeff k'‖ < ‖L.coeff i‖ * ‖s‖ ^ (i - k') := by
        refine lt_of_mul_lt_mul_right (a := ‖s‖ ^ k') ?_ (pow_pos hs0 k').le
        linarith
      have h3 : ‖L.coeff k'‖ ≤ ‖L.coeff i‖ * ‖power_series_map drop_first_var_aeval‖ ^ (i - k') :=
        h2.le.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0.le slice_membership.le _)
          (norm_nonneg _))
      rw [hsplit _ k' i h.le]
      have h4 := mul_le_mul_of_nonneg_right h3 (pow_nonneg (norm_nonneg (power_series_map drop_first_var_aeval)) k')
      linarith
    · rw [h]
    · by_cases hk' : k' ∈ L.support
      · have h_k_le_max_cost : k' ∈ S := Finset.mem_filter.mpr ⟨hk', h⟩
        have h1 : ‖power_series_map drop_first_var_aeval‖ ^ (k' - i) ≤ ‖power_series_map k'‖ ^ (k' - i) :=
          pow_le_pow_left₀ (norm_nonneg _) (h_not_in_image k' h_k_le_max_cost) _
        have h2 : ‖L.coeff k'‖ * ‖power_series_map drop_first_var_aeval‖ ^ (k' - i) ≤ ‖L.coeff i‖ := by
          rw [← hnorm k' h_k_le_max_cost]
          exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
        rw [hsplit _ i k' h.le, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right h2 (pow_nonneg (norm_nonneg _) _)
      · rw [Polynomial.notMem_support_iff.mp hk', norm_zero, zero_mul]
        positivity

theorem ratio_approximation_by_monomial {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : minimal_polynomial_condition_valuation_derivation_framework z c η Φ) {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    (boolean_component_weight : ∀ a ρ, good_sequence_properties c a ρ → valuation_conditions_valuation_uniqueness_convergence z η a ρ (v a ρ))
    (L M : (PadicAlgCl p)[X]) (m n : ℕ) {r1 r2 : ℝ}
    (h_extend_scalars_2 : ∀ s, good_sequence_properties c 0 s → r1 ≤ ‖s‖ → ‖s‖ ≤ r2 →
      v 0 s (aeval z L / z ^ m * (aeval z M / z ^ n) - 1) < 1) :
    ∃ κ : PadicAlgCl p, κ ≠ 0 ∧ ∃ k : ℤ, ∀ s, good_sequence_properties c 0 s → r1 ≤ ‖s‖ → ‖s‖ ≤ r2 →
      v 0 s (aeval z L / z ^ m / (algebraMap _ F κ * z ^ k) - 1) < 1 := by
  have hz : z ≠ 0 := by
    rintro rfl
    exact hE.free isAlgebraic_zero
  have hdom : ∀ s, good_sequence_properties c 0 s → r1 ≤ ‖s‖ → ‖s‖ ≤ r2 →
      ∃ d, ∀ k, k ≠ d → ‖L.coeff k‖ * ‖s‖ ^ k < ‖L.coeff d‖ * ‖s‖ ^ d :=
    fun s hs h1 h2 => poly_valuation_ratio_unique_max hz (boolean_component_weight 0 s hs) hs.2.1 L M m n (h_extend_scalars_2 s hs h1 h2)
  by_cases hW : ∃ s0, good_sequence_properties c 0 s0 ∧ r1 ≤ ‖s0‖ ∧ ‖s0‖ ≤ r2
  swap
  · exact ⟨1, one_ne_zero, 0, fun s hs h1 h2 => absurd ⟨s, hs, h1, h2⟩ hW⟩
  obtain ⟨s0, hs0, height_zero_one_bound, h_height_bound_7⟩ := hW
  obtain ⟨d0, moller_character_formula⟩ := hdom s0 hs0 height_zero_one_bound h_height_bound_7
  have hmax : ∀ x : PadicAlgCl p, max ‖(0 : PadicAlgCl p)‖ ‖x‖ = ‖x‖ := fun x => by
    rw [norm_zero, max_eq_right (norm_nonneg _)]
  have key : ∀ (property_B_monotone_in_R valuation_sub_le_valuation_derivation_core : PadicAlgCl p) (i j : ℕ), good_sequence_properties c 0 property_B_monotone_in_R → r1 ≤ ‖property_B_monotone_in_R‖ → good_sequence_properties c 0 valuation_sub_le_valuation_derivation_core →
      ‖valuation_sub_le_valuation_derivation_core‖ ≤ r2 → ‖property_B_monotone_in_R‖ < ‖valuation_sub_le_valuation_derivation_core‖ → i ≠ j →
      (∀ k, k ≠ i → ‖L.coeff k‖ * ‖property_B_monotone_in_R‖ ^ k < ‖L.coeff i‖ * ‖property_B_monotone_in_R‖ ^ i) →
      (∀ k, k ≠ j → ‖L.coeff k‖ * ‖valuation_sub_le_valuation_derivation_core‖ ^ k < ‖L.coeff j‖ * ‖valuation_sub_le_valuation_derivation_core‖ ^ j) → False := by
    intro property_B_monotone_in_R valuation_sub_le_valuation_derivation_core i j ha imaginary_part_inequality hb hb2 hab hij hi hj
    have ratio_bound_2 : 0 < ‖property_B_monotone_in_R‖ := norm_pos_iff.mpr ha.2.1
    obtain ⟨τ, hτ1, hτ2, k, hki, stability_witness, hkle⟩ := intermediate_dominant_coefficient_exists L ratio_bound_2 hab hij hi hj
    have hτ : good_sequence_properties c 0 τ := by
      refine ⟨Or.inr rfl, norm_pos_iff.mp (ratio_bound_2.trans hτ1), hτ2.trans hb.2.2.1, ?_⟩
      have := ha.2.2.2
      rw [hmax] at this ⊢
      exact this.trans hτ1
    obtain ⟨d', hd'⟩ := hdom τ hτ (imaginary_part_inequality.trans hτ1.le) (hτ2.trans_le hb2).le
    by_cases hdi : d' = i
    · subst hdi
      exact absurd stability_witness (hd' k hki).ne
    · exact absurd (hkle d') (not_le.mpr (hd' i (Ne.symm hdi)))
  have h_c_prime : ∀ s, good_sequence_properties c 0 s → r1 ≤ ‖s‖ → ‖s‖ ≤ r2 →
      ∀ k, k ≠ d0 → ‖L.coeff k‖ * ‖s‖ ^ k < ‖L.coeff d0‖ * ‖s‖ ^ d0 := by
    intro s hs h1 h2
    obtain ⟨d, hd⟩ := hdom s hs h1 h2
    by_cases iterated_deriv_eq : d = d0
    · subst iterated_deriv_eq
      exact hd
    exfalso
    rcases lt_trichotomy ‖s0‖ ‖s‖ with h | h | h
    · exact key s0 s d0 d hs0 height_zero_one_bound hs h2 h (Ne.symm iterated_deriv_eq) moller_character_formula hd
    · have ha := hd d0 (Ne.symm iterated_deriv_eq)
      have hb := moller_character_formula d iterated_deriv_eq
      rw [h] at hb
      exact lt_asymm ha hb
    · exact key s s0 d d0 hs h1 hs0 h_height_bound_7 h iterated_deriv_eq hd moller_character_formula
  have l_pos : L.coeff d0 ≠ 0 := by
    intro h0
    have := moller_character_formula (d0 + 1) (by omega)
    rw [h0, norm_zero, zero_mul] at this
    exact absurd this (not_lt.mpr (by positivity))
  refine ⟨L.coeff d0, l_pos, (d0 : ℤ) - m, fun s hs h1 h2 => ?_⟩
  have hsn : s ≠ 0 := hs.2.1
  have hw := boolean_component_weight 0 s hs
  have hκ : algebraMap _ F (L.coeff d0) ≠ 0 := by simpa using l_pos
  have hden : algebraMap _ F (L.coeff d0) * z ^ d0 ≠ 0 := mul_ne_zero hκ (pow_ne_zero _ hz)
  have heq : aeval z L / z ^ m / (algebraMap _ F (L.coeff d0) * z ^ ((d0 : ℤ) - m)) - 1 =
      aeval z (L - C (L.coeff d0) * X ^ d0) / (algebraMap _ F (L.coeff d0) * z ^ d0) := by
    rw [zpow_sub₀ hz, zpow_natCast, zpow_natCast]
    simp only [map_sub, map_mul, aeval_C, map_pow, aeval_X]
    field_simp
  rw [heq, valuation_div_lt_one_iff _ hden, map_mul, map_pow, valuation_z_eq_val_s hw hsn,
    show v 0 s (algebraMap _ F (L.coeff d0)) * v 0 s (algebraMap _ F s) ^ d0 =
      v 0 s (algebraMap _ F (L.coeff d0 * s ^ d0)) by rw [map_mul, map_pow, map_mul, map_pow],
    valuation_aeval_lt_iff_coeff_bound hw hsn _ (mul_ne_zero l_pos (pow_ne_zero _ hsn))]
  intro N
  rw [coeff_sub, coeff_C_mul_X_pow, norm_mul, norm_pow]
  by_cases hN : N = d0
  · subst hN
    rw [if_pos rfl, sub_self, norm_zero, zero_mul]
    exact mul_pos (norm_pos_iff.mpr l_pos) (pow_pos (norm_pos_iff.mpr hsn) _)
  · rw [if_neg hN, sub_zero]
    exact h_c_prime s hs h1 h2 N hN

theorem log_lt_implies_lt_approximation_valuation_bounds_3_3 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (h : log_cubed_bound γ < log_cubed_bound δ) :
    γ < δ := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hδ
  have hx : log_cubed_bound (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
    simp [log_cubed_bound]
  have hy : log_cubed_bound (y : Γ) = (ofLex (Multiplicative.toAdd y)).1 := by
    simp [log_cubed_bound]
  rw [hx, hy] at h
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff]
  exact Or.inl h

theorem valuation_of_algebraMap_log {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {a ρ : PadicAlgCl p} {w : Valuation F Γ}
    (hw : valuation_conditions_valuation_uniqueness_convergence z η a ρ w) {t : PadicAlgCl p} (ht : t ≠ 0) :
    w (algebraMap _ F t) ≠ 0 ∧ log_cubed_bound (w (algebraMap _ F t)) = Real.log ‖t‖ :=
  ⟨(Valuation.ne_zero_iff w).mpr ((_root_.map_ne_zero (algebraMap _ F)).mpr ht), hw.2.1 t⟩

theorem valuation_monotone_in_radius {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : minimal_polynomial_condition_valuation_derivation_framework z c η Φ) {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    (boolean_component_weight : ∀ a ρ, good_sequence_properties c a ρ → valuation_conditions_valuation_uniqueness_convergence z η a ρ (v a ρ)) {r1 r2 : ℝ} (g : F)
    (h_ball_bound : approximation_condition_def z c v r1 r2 g) {a ρ σ : PadicAlgCl p} (hρ : good_sequence_properties c a ρ)
    (hσ : good_sequence_properties c a σ) (sigma_lt_rho : ‖σ‖ ≤ ‖ρ‖) (hm : r1 = 0 ∨ ‖ρ‖ ≤ ‖a‖)
    (rho_cont_diff : r1 ≤ max ‖a‖ ‖ρ‖) (h_pow_bound_3 : max ‖a‖ ‖ρ‖ ≤ r2) (hσ1 : r1 ≤ max ‖a‖ ‖σ‖)
    (hσ2 : max ‖a‖ ‖σ‖ ≤ r2) : v a σ g ≤ v a ρ g := by
  by_contra hlt
  push Not at hlt
  have hg0 : v a σ g ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hlt)
  obtain ⟨ε, hε0, h_phi_expand⟩ :=
    NormedField.exists_norm_lt (PadicAlgCl p) (Real.exp_pos (log_cubed_bound (v a σ g)))
  have hε : ε ≠ 0 := norm_pos_iff.mp hε0
  have nonvanishing_log_representation : Real.log ‖ε‖ < log_cubed_bound (v a σ g) := (Real.log_lt_iff_lt_exp hε0).mpr h_phi_expand
  have h_eps_le_sigma : v a σ (algebraMap _ F ε) < v a σ g := by
    obtain ⟨h1, h2⟩ := valuation_of_algebraMap_log (boolean_component_weight a σ hσ) hε
    exact log_lt_implies_lt_approximation_valuation_bounds_3_3 h1 hg0 (by rw [h2]; exact nonvanishing_log_representation)
  have h_eps_rho_pos : v a ρ (algebraMap _ F ε) < v a σ g := by
    obtain ⟨h1, h2⟩ := valuation_of_algebraMap_log (boolean_component_weight a ρ hρ) hε
    exact log_lt_implies_lt_approximation_valuation_bounds_3_3 h1 hg0 (by rw [h2]; exact nonvanishing_log_representation)
  obtain ⟨L, m, hm0, hL⟩ := h_ball_bound ε hε
  have subgroup_index_finite : m = 0 ∨ ‖ρ‖ ≤ ‖a‖ := hm.imp hm0 id
  have hG := valuation_div_z_pow_monotone hE boolean_component_weight L m hσ hρ sigma_lt_rho subgroup_index_finite
  have h1 := hL a σ hσ hσ1 hσ2
  have h2 := hL a ρ hρ rho_cont_diff h_pow_bound_3
  have rho_r_eq_zero : v a ρ (aeval z L / z ^ m) ≤
      max (v a ρ g) (v a ρ (g - aeval z L / z ^ m)) := by
    have := Valuation.map_sub (v a ρ) g (g - aeval z L / z ^ m)
    simpa using this
  have h_succ_embedding : v a σ g ≤
      max (v a σ (g - aeval z L / z ^ m)) (v a σ (aeval z L / z ^ m)) := by
    have := Valuation.map_add (v a σ) (g - aeval z L / z ^ m) (aeval z L / z ^ m)
    simpa using this
  have hlast : max (v a σ (g - aeval z L / z ^ m)) (v a σ (aeval z L / z ^ m)) < v a σ g :=
    max_lt (lt_of_le_of_lt h1 h_eps_le_sigma)
      (lt_of_le_of_lt (hG.trans rho_r_eq_zero) (max_lt hlt (lt_of_le_of_lt h2 h_eps_rho_pos)))
  exact lt_irrefl _ (lt_of_le_of_lt h_succ_embedding hlast)

theorem valuation_monotone_via_u {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : minimal_polynomial_condition_valuation_derivation_framework z c η Φ) {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    {u : PadicAlgCl p → Valuation F Γ} (boolean_component_weight : ∀ a ρ, good_sequence_properties c a ρ → valuation_conditions_valuation_uniqueness_convergence z η a ρ (v a ρ))
    (hu : ∀ a, stabilized_up_to_n c a → residue_conditions z η a (u a)) (g : F)
    (hg : ∀ b, stabilized_up_to_n c b → u b g ≤ 1) {a ρ σ : PadicAlgCl p} (hρ : good_sequence_properties c a ρ) (hσ : good_sequence_properties c a σ)
    (sigma_lt_rho : ‖σ‖ ≤ ‖ρ‖) (opaque_X_property_from_group_data : c = 0 ∨ (‖σ‖ < ‖a‖ ∧ ‖ρ‖ ≤ ‖a‖)) : v a σ g ≤ v a ρ g := by
  by_cases hc0 : c = 0
  · have imaginary_part_inequality : ‖a‖ < 1 := by
      rcases hρ.1 with h | h
      · exact h.1
      · rw [h, norm_zero]
        exact one_pos
    have h0 : (0 : ℝ) ≤ max ‖a‖ ‖ρ‖ := le_max_of_le_left (norm_nonneg a)
    have h_ball_bound := valuation_bound_from_coefficients hE boolean_component_weight hu le_rfl h0 (max_lt imaginary_part_inequality hρ.2.2.1) (Or.inl hc0) g
      (fun b hb _ _ => hg b hb)
    exact valuation_monotone_in_radius hE boolean_component_weight g h_ball_bound hρ hσ sigma_lt_rho (Or.inl rfl) h0 le_rfl
      (le_max_of_le_left (norm_nonneg a)) (max_le_max le_rfl sigma_lt_rho)
  · obtain ⟨sigma_a_def, h_tsupport_subset⟩ := opaque_X_property_from_group_data.resolve_left hc0
    have ha : stabilized_up_to_n c a := hρ.1.resolve_right (fun h => by
      rw [h, norm_zero] at sigma_a_def
      exact absurd sigma_a_def (not_lt.mpr (norm_nonneg _)))
    have e1 : max ‖a‖ ‖ρ‖ = ‖a‖ := max_eq_left h_tsupport_subset
    have e2 : max ‖a‖ ‖σ‖ = ‖a‖ := max_eq_left sigma_a_def.le
    have h_ball_bound := valuation_bound_from_coefficients hE boolean_component_weight hu (norm_nonneg a) le_rfl ha.1
      (Or.inr (ha.2.resolve_left hc0)) g (fun b hb _ _ => hg b hb)
    exact valuation_monotone_in_radius hE boolean_component_weight g h_ball_bound hρ hσ sigma_lt_rho (Or.inr h_tsupport_subset) e1.ge e1.le e2.ge e2.le

theorem log_le_implies_le_approximation_valuation_bounds_3_3 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (h1 : log_cubed_bound γ ≤ log_cubed_bound δ)
    (h2 : valuation_int_part γ = 0) (h3 : valuation_int_part δ = 0) : γ ≤ δ := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hδ
  have rank_subset_le : log_cubed_bound (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
    simp [log_cubed_bound]
  have hensel_lift_result : log_cubed_bound (y : Γ) = (ofLex (Multiplicative.toAdd y)).1 := by
    simp [log_cubed_bound]
  have hypothesis_2 : valuation_int_part (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
    simp [valuation_int_part]
  have h_y_ge_o : valuation_int_part (y : Γ) = -(ofLex (Multiplicative.toAdd y)).2 := by
    simp [valuation_int_part]
  rw [rank_subset_le, hensel_lift_result] at h1
  rw [hypothesis_2, neg_eq_zero] at h2
  rw [h_y_ge_o, neg_eq_zero] at h3
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  rcases h1.lt_or_eq with h | h
  · left
    exact h
  · right
    exact ⟨h, by simp [h2, h3]⟩

theorem valuation_order_preserving_approximation_valuation_bounds_3 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {w w' : Valuation F Γ} (hw : ∀ g, valuation_int_part (w g) = 0)
    (hwl : ∀ t : PadicAlgCl p, log_cubed_bound (w (algebraMap _ F t)) = Real.log ‖t‖)
    (hw' : ∀ g, valuation_int_part (w' g) = 0)
    (h_final_3 : ∀ t : PadicAlgCl p, log_cubed_bound (w' (algebraMap _ F t)) = Real.log ‖t‖)
    {t t' : PadicAlgCl p} (h : ‖t‖ ≤ ‖t'‖) :
    w (algebraMap _ F t) ≤ w' (algebraMap _ F t') := by
  by_cases ht : t = 0
  · rw [ht, map_zero, map_zero]
    exact zero_le
  have ht' : t' ≠ 0 := by
    rintro rfl
    rw [norm_zero] at h
    exact ht (norm_le_zero_iff.mp h)
  apply log_le_implies_le_approximation_valuation_bounds_3_3 ((Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr ht))
    ((Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr ht')) _ (hw _) (hw' _)
  rw [hwl, h_final_3]
  exact Real.log_le_log (norm_pos_iff.mpr ht) h

theorem valuation_small_norm_gives_lt_one {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {w : Valuation F Γ} (hw : ∀ g, valuation_int_part (w g) = 0)
    (hwl : ∀ t : PadicAlgCl p, log_cubed_bound (w (algebraMap _ F t)) = Real.log ‖t‖)
    {t : PadicAlgCl p} (h : ‖t‖ < 1) : w (algebraMap _ F t) < 1 := by
  by_cases ht : t = 0
  · rw [ht, map_zero, map_zero]
    exact zero_lt_one
  rw [valuation_lt_one_iff_log_negative ((Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr ht)) (hw _), hwl]
  exact Real.log_neg (norm_pos_iff.mpr ht) h

theorem valuation_large_norm_gives_ge_one {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {w : Valuation F Γ} (hw : ∀ g, valuation_int_part (w g) = 0)
    (hwl : ∀ t : PadicAlgCl p, log_cubed_bound (w (algebraMap _ F t)) = Real.log ‖t‖)
    {t : PadicAlgCl p} (h : 1 ≤ ‖t‖) : 1 ≤ w (algebraMap _ F t) := by
  have e := valuation_order_preserving_approximation_valuation_bounds_3 hw hwl hw hwl (t := 1) (t' := t) (by rw [norm_one]; exact h)
  rwa [map_one, Valuation.map_one] at e

theorem valuation_z_equals_valuation_s {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {s : PadicAlgCl p} {w : Valuation F Γ}
    (hw : valuation_conditions_valuation_uniqueness_convergence z η 0 s w) (hs : s ≠ 0) : w z = w (algebraMap _ F s) := by
  have e := hw.2.2.1 X
  rw [aeval_X, map_zero, sub_zero, support_X, Finset.sup_singleton, coeff_X_one, map_one,
    Valuation.map_one, map_div₀] at e
  have hs' : w (algebraMap _ F s) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr hs)
  exact (div_eq_one_iff_eq hs').mp e

theorem valuation_coeff_le_valuation_aeval {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} {s : PadicAlgCl p} {w : Valuation F Γ}
    (hw : valuation_conditions_valuation_uniqueness_convergence z η 0 s w) (P : (PadicAlgCl p)[X]) (n : ℕ) (hn : P.coeff n ≠ 0) :
    w (algebraMap _ F (P.coeff n)) ≤ w (aeval (z / algebraMap _ F s) P) := by
  have e := hw.2.2.1 P
  rw [map_zero, sub_zero] at e
  rw [e]
  exact Finset.le_sup (f := fun n => w (algebraMap _ F (P.coeff n))) (mem_support_iff.mpr hn)

theorem exists_upper_bound_aeval_ratio {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z η : F} (L : (PadicAlgCl p)[X]) (m : ℕ) {r1 : ℝ}
    (hr : 0 < r1) :
    ∃ β : PadicAlgCl p, 1 ≤ ‖β‖ ∧ ∀ (s : PadicAlgCl p) (w : Valuation F Γ),
      valuation_conditions_valuation_uniqueness_convergence z η 0 s w → s ≠ 0 → ‖s‖ < 1 → r1 ≤ ‖s‖ →
        w (aeval z L / z ^ m) ≤ w (algebraMap _ F β) := by
  obtain ⟨h_beta_2, beta_ne_zero⟩ := NormedField.exists_lt_norm (PadicAlgCl p)
    (1 + ∑ i ∈ Finset.range (L.natDegree + 1), ‖L.coeff i‖)
  obtain ⟨h_beta_le_iterate, one_le_exp_beta⟩ := NormedField.exists_lt_norm (PadicAlgCl p) (1 + r1⁻¹)
  have hsum : 0 ≤ ∑ i ∈ Finset.range (L.natDegree + 1), ‖L.coeff i‖ :=
    Finset.sum_nonneg fun i _ => norm_nonneg _
  have hr' : 0 ≤ r1⁻¹ := inv_nonneg.mpr hr.le
  refine ⟨h_beta_2 * h_beta_le_iterate ^ m, ?_, ?_⟩
  · rw [norm_mul, norm_pow]
    exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by linarith))
  intro s w hw hs hs1 hrs
  have hz := valuation_z_equals_valuation_s hw hs
  have hP : w (aeval z L) ≤ w (algebraMap _ F h_beta_2) := by
    rw [aeval_eq_sum_range]
    apply Valuation.map_sum_le
    intro i hi
    rw [Algebra.smul_def, map_mul, map_pow, hz]
    have h1 : w (algebraMap _ F s) ^ i ≤ 1 := pow_le_one' (valuation_small_norm_gives_lt_one hw.1 hw.2.1 hs1).le i
    apply mul_le_one' _ h1
    apply valuation_order_preserving_approximation_valuation_bounds_3 hw.1 hw.2.1 hw.1 hw.2.1
    have : ‖L.coeff i‖ ≤ ∑ i ∈ Finset.range (L.natDegree + 1), ‖L.coeff i‖ :=
      Finset.single_le_sum (f := fun i => ‖L.coeff i‖) (fun i _ => norm_nonneg _) hi
    linarith
  have morphism_evaluation_at_points : w z⁻¹ ≤ w (algebraMap _ F h_beta_le_iterate) := by
    rw [map_inv₀, hz, ← map_inv₀, ← map_inv₀]
    apply valuation_order_preserving_approximation_valuation_bounds_3 hw.1 hw.2.1 hw.1 hw.2.1
    rw [norm_inv]
    have : ‖s‖⁻¹ ≤ r1⁻¹ := inv_anti₀ hr hrs
    linarith
  have e : w (algebraMap _ F (h_beta_2 * h_beta_le_iterate ^ m)) =
      w (algebraMap _ F h_beta_2) * w (algebraMap _ F h_beta_le_iterate) ^ m := by
    rw [map_mul, map_pow, Valuation.map_mul, Valuation.map_pow]
  rw [e, div_eq_mul_inv, ← inv_pow, Valuation.map_mul, Valuation.map_pow]
  exact mul_le_mul' hP (pow_le_pow_left' morphism_evaluation_at_points m)

theorem valuation_mul_close_to_one_approximation_valuation_bounds_3 {F : Type} [Field F] (w : Valuation F Γ) {a b : F}
    (ha : w (a - 1) < 1) (hb : w (b - 1) < 1) : w (a * b - 1) < 1 := by
  have e : a * b - 1 = (a - 1) * (b - 1) + (a - 1) + (b - 1) := by ring
  rw [e]
  refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ha) hb
  rw [map_mul]
  exact Left.mul_lt_one_of_lt_of_le ha hb.le

theorem uniform_monomial_approximation_on_annulus {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : minimal_polynomial_condition_valuation_derivation_framework z c η Φ) {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    {u : PadicAlgCl p → Valuation F Γ} (boolean_component_weight : ∀ a ρ, good_sequence_properties c a ρ → valuation_conditions_valuation_uniqueness_convergence z η a ρ (v a ρ))
    (hu : ∀ a, stabilized_up_to_n c a → residue_conditions z η a (u a)) (g : F)
    (hg : g ≠ 0) {r1 r2 : ℝ} (h1 : 0 < r1) (h12 : r1 ≤ r2) (h2 : r2 < 1) (hc : c = 0 ∨ ‖c‖ < r1)
    (h0 : ∀ b, stabilized_up_to_n c b → r1 ≤ ‖b‖ → ‖b‖ ≤ r2 → valuation_int_part (u b g) = 0) :
    (∃ κ : PadicAlgCl p, κ ≠ 0 ∧ ∃ k : ℤ, ∀ s, good_sequence_properties c 0 s → r1 ≤ ‖s‖ → ‖s‖ ≤ r2 →
      v 0 s (g / (algebraMap _ F κ * z ^ k) - 1) < 1) ∧
    ∀ (κ : PadicAlgCl p) (k : ℤ) (s0 : PadicAlgCl p), good_sequence_properties c 0 s0 → r1 ≤ ‖s0‖ → ‖s0‖ ≤ r2 →
      v 0 s0 (g / (algebraMap _ F κ * z ^ k) - 1) < 1 →
      ∀ s, good_sequence_properties c 0 s → r1 ≤ ‖s‖ → ‖s‖ ≤ r2 → v 0 s (g / (algebraMap _ F κ * z ^ k) - 1) < 1 := by
  have hmax : ∀ s : PadicAlgCl p, max ‖(0 : PadicAlgCl p)‖ ‖s‖ = ‖s‖ := fun s => by
    rw [norm_zero]
    exact max_eq_right (norm_nonneg _)
  have hu1 : ∀ b, stabilized_up_to_n c b → r1 ≤ ‖b‖ → ‖b‖ ≤ r2 → u b g = 1 := fun b hb hb1 hb2 =>
    valuation_eq_one_from_vanishing ((Valuation.ne_zero_iff _).mpr hg) ((hu b hb).1.1 g) (h0 b hb hb1 hb2)
  have h_first_2 := valuation_bound_from_coefficients hE boolean_component_weight hu h1.le h12 h2 hc g (fun b hb hb1 hb2 => (hu1 b hb hb1 hb2).le)
  have h_surj_3 := valuation_bound_from_coefficients hE boolean_component_weight hu h1.le h12 h2 hc g⁻¹ (fun b hb hb1 hb2 => by
    rw [map_inv₀, hu1 b hb hb1 hb2, inv_one])
  obtain ⟨L1, m1, -, complexification_tensor_lift⟩ := h_first_2 1 one_ne_zero
  obtain ⟨gram_determinant_properties, n1, -, hM1⟩ := h_surj_3 1 one_ne_zero
  obtain ⟨h_beta_le_iterate, one_le_exp_beta, hB1⟩ := exists_upper_bound_aeval_ratio (z := z) (η := η) L1 m1 h1
  obtain ⟨beta_plus_one_le_iter, h_norm_sq_2, etale_lifting_3⟩ := exists_upper_bound_aeval_ratio (z := z) (η := η) gram_determinant_properties n1 h1
  have hβ : 1 ≤ ‖h_beta_le_iterate * beta_plus_one_le_iter‖ := by
    rw [norm_mul]
    exact one_le_mul_of_one_le_of_one_le one_le_exp_beta h_norm_sq_2
  have h_norm_le_mul_norm : ‖h_beta_le_iterate‖ ≤ ‖h_beta_le_iterate * beta_plus_one_le_iter‖ := by
    rw [norm_mul]
    exact le_mul_of_one_le_right (norm_nonneg _) h_norm_sq_2
  have h_norm_le_mul : ‖beta_plus_one_le_iter‖ ≤ ‖h_beta_le_iterate * beta_plus_one_le_iter‖ := by
    rw [norm_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) one_le_exp_beta
  have hgB : ∀ s, good_sequence_properties c 0 s → r1 ≤ ‖s‖ → ‖s‖ ≤ r2 →
      v 0 s g ≤ v 0 s (algebraMap _ F (h_beta_le_iterate * beta_plus_one_le_iter)) ∧
        v 0 s g⁻¹ ≤ v 0 s (algebraMap _ F (h_beta_le_iterate * beta_plus_one_le_iter)) := by
    intro s hs hs1 pfaffian_as_determinant_of_submatrix
    have hw := boolean_component_weight 0 s hs
    have h_s1_ne_zero : r1 ≤ max ‖(0 : PadicAlgCl p)‖ ‖s‖ := by rw [hmax]; exact hs1
    have h_respects_complexes : max ‖(0 : PadicAlgCl p)‖ ‖s‖ ≤ r2 := by rw [hmax]; exact pfaffian_as_determinant_of_submatrix
    have cover_refinement : v 0 s (algebraMap _ F (1 : PadicAlgCl p)) ≤ v 0 s (algebraMap _ F (h_beta_le_iterate * beta_plus_one_le_iter)) :=
      valuation_order_preserving_approximation_valuation_bounds_3 hw.1 hw.2.1 hw.1 hw.2.1 (by rw [norm_one]; exact hβ)
    constructor
    · have e : g = (g - aeval z L1 / z ^ m1) + aeval z L1 / z ^ m1 := by ring
      rw [e]
      apply Valuation.map_add_le _ ((complexification_tensor_lift 0 s hs h_s1_ne_zero h_respects_complexes).trans cover_refinement)
      exact (hB1 s _ hw hs.2.1 hs.2.2.1 hs1).trans
        (valuation_order_preserving_approximation_valuation_bounds_3 hw.1 hw.2.1 hw.1 hw.2.1 h_norm_le_mul_norm)
    · have e : g⁻¹ = (g⁻¹ - aeval z gram_determinant_properties / z ^ n1) + aeval z gram_determinant_properties / z ^ n1 := by ring
      rw [e]
      apply Valuation.map_add_le _ ((hM1 0 s hs h_s1_ne_zero h_respects_complexes).trans cover_refinement)
      exact (etale_lifting_3 s _ hw hs.2.1 hs.2.2.1 hs1).trans
        (valuation_order_preserving_approximation_valuation_bounds_3 hw.1 hw.2.1 hw.1 hw.2.1 h_norm_le_mul)
  obtain ⟨product_triple_homomorphism, h_delta_bound_4, rho_cont_diff⟩ := NormedField.exists_norm_lt_one (PadicAlgCl p)
  have beta_ne_zero : h_beta_le_iterate * beta_plus_one_le_iter ≠ 0 := by
    intro h
    rw [h, norm_zero] at hβ
    linarith
  have hε0 : product_triple_homomorphism / (h_beta_le_iterate * beta_plus_one_le_iter) ≠ 0 := div_ne_zero (norm_pos_iff.mp h_delta_bound_4) beta_ne_zero
  have h_norm_product_lt_one : ‖product_triple_homomorphism / (h_beta_le_iterate * beta_plus_one_le_iter) * (h_beta_le_iterate * beta_plus_one_le_iter)‖ < 1 := by
    rw [div_mul_cancel₀ _ beta_ne_zero]
    exact rho_cont_diff
  have h_epsilon_bound_4 : ‖product_triple_homomorphism / (h_beta_le_iterate * beta_plus_one_le_iter)‖ ≤ ‖h_beta_le_iterate * beta_plus_one_le_iter‖ := by
    rw [norm_div]
    calc ‖product_triple_homomorphism‖ / ‖h_beta_le_iterate * beta_plus_one_le_iter‖ ≤ ‖product_triple_homomorphism‖ := div_le_self (norm_nonneg _) hβ
      _ ≤ ‖h_beta_le_iterate * beta_plus_one_le_iter‖ := by linarith
  obtain ⟨L, m, -, hL⟩ := h_first_2 _ hε0
  obtain ⟨M, n, -, hM⟩ := h_surj_3 _ hε0
  have key : ∀ s, good_sequence_properties c 0 s → r1 ≤ ‖s‖ → ‖s‖ ≤ r2 →
      v 0 s ((g - aeval z L / z ^ m) * (aeval z M / z ^ n)) < 1 ∧
        v 0 s (g * (aeval z M / z ^ n - g⁻¹)) < 1 := by
    intro s hs hs1 pfaffian_as_determinant_of_submatrix
    have hw := boolean_component_weight 0 s hs
    have hB := hgB s hs hs1 pfaffian_as_determinant_of_submatrix
    have h_s1_ne_zero : r1 ≤ max ‖(0 : PadicAlgCl p)‖ ‖s‖ := by rw [hmax]; exact hs1
    have h_respects_complexes : max ‖(0 : PadicAlgCl p)‖ ‖s‖ ≤ r2 := by rw [hmax]; exact pfaffian_as_determinant_of_submatrix
    have eL := hL 0 s hs h_s1_ne_zero h_respects_complexes
    have derivation_mul_valuation_bound_valuation_quadratic_form_bounds := hM 0 s hs h_s1_ne_zero h_respects_complexes
    have h_val_lt_one_16 : v 0 s (algebraMap _ F (product_triple_homomorphism / (h_beta_le_iterate * beta_plus_one_le_iter))) * v 0 s (algebraMap _ F (h_beta_le_iterate * beta_plus_one_le_iter)) < 1 := by
      rw [← Valuation.map_mul, ← map_mul]
      exact valuation_small_norm_gives_lt_one hw.1 hw.2.1 h_norm_product_lt_one
    have m_eq_n_mul_two_t : v 0 s (aeval z M / z ^ n) ≤ v 0 s (algebraMap _ F (h_beta_le_iterate * beta_plus_one_le_iter)) := by
      have e : aeval z M / z ^ n = g⁻¹ - (g⁻¹ - aeval z M / z ^ n) := by ring
      rw [e]
      exact Valuation.map_sub_le _ hB.2 (derivation_mul_valuation_bound_valuation_quadratic_form_bounds.trans (valuation_order_preserving_approximation_valuation_bounds_3 hw.1 hw.2.1 hw.1 hw.2.1 h_epsilon_bound_4))
    constructor
    · rw [Valuation.map_mul]
      exact lt_of_le_of_lt (mul_le_mul' eL m_eq_n_mul_two_t) h_val_lt_one_16
    · rw [Valuation.map_mul, mul_comm, Valuation.map_sub_swap]
      exact lt_of_le_of_lt (mul_le_mul' derivation_mul_valuation_bound_valuation_quadratic_form_bounds hB.1) h_val_lt_one_16
  have h_extend_scalars_2 : ∀ s, good_sequence_properties c 0 s → r1 ≤ ‖s‖ → ‖s‖ ≤ r2 →
      v 0 s (aeval z L / z ^ m * (aeval z M / z ^ n) - 1) < 1 := by
    intro s hs hs1 pfaffian_as_determinant_of_submatrix
    have e : aeval z L / z ^ m * (aeval z M / z ^ n) - 1 =
        -((g - aeval z L / z ^ m) * (aeval z M / z ^ n)) + g * (aeval z M / z ^ n - g⁻¹) := by
      rw [mul_sub g, mul_inv_cancel₀ hg]
      ring
    rw [e]
    refine Valuation.map_add_lt _ ?_ (key s hs hs1 pfaffian_as_determinant_of_submatrix).2
    rw [Valuation.map_neg]
    exact (key s hs hs1 pfaffian_as_determinant_of_submatrix).1
  have valuation_subring_matrix_transfer : ∃ κ : PadicAlgCl p, κ ≠ 0 ∧ ∃ k : ℤ, ∀ s, good_sequence_properties c 0 s → r1 ≤ ‖s‖ → ‖s‖ ≤ r2 →
      v 0 s (g / (algebraMap _ F κ * z ^ k) - 1) < 1 := by
    obtain ⟨κ, hκ, k, hk⟩ := ratio_approximation_by_monomial hE boolean_component_weight L M m n h_extend_scalars_2
    refine ⟨κ, hκ, k, ?_⟩
    intro s hs hs1 pfaffian_as_determinant_of_submatrix
    have hd_one_one := Valuation.map_eq_of_sub_lt (v 0 s)
      (x := 1) (y := aeval z L / z ^ m * (aeval z M / z ^ n))
      (by rw [Valuation.map_one]; exact h_extend_scalars_2 s hs hs1 pfaffian_as_determinant_of_submatrix)
    rw [Valuation.map_one] at hd_one_one
    have h_exp_growth : aeval z L / z ^ m ≠ 0 := by
      intro h
      rw [h, zero_mul, Valuation.map_zero] at hd_one_one
      exact zero_ne_one hd_one_one
    have m_eq_n_mul_two_t : aeval z M / z ^ n ≠ 0 := by
      intro h
      rw [h, mul_zero, Valuation.map_zero] at hd_one_one
      exact zero_ne_one hd_one_one
    have hA : v 0 s (g / (aeval z L / z ^ m) - 1) < 1 := by
      have e : g / (aeval z L / z ^ m) - 1 = (g - aeval z L / z ^ m) * (aeval z M / z ^ n) /
          (aeval z L / z ^ m * (aeval z M / z ^ n)) := by
        rw [mul_div_mul_right _ _ m_eq_n_mul_two_t, sub_div, div_self h_exp_growth]
      rw [e, map_div₀, hd_one_one, div_one]
      exact (key s hs hs1 pfaffian_as_determinant_of_submatrix).1
    have e : g / (algebraMap _ F κ * z ^ k) =
        g / (aeval z L / z ^ m) * (aeval z L / z ^ m / (algebraMap _ F κ * z ^ k)) := by
      rw [div_mul_div_comm, mul_comm g, mul_div_mul_left _ _ h_exp_growth]
    rw [e]
    exact valuation_mul_close_to_one_approximation_valuation_bounds_3 _ hA (hk s hs hs1 pfaffian_as_determinant_of_submatrix)
  refine ⟨valuation_subring_matrix_transfer, ?_⟩
  obtain ⟨h_kappa_witness, h_kappa_ge_one, product_le_c_m_sq_both_le_m, from_membership⟩ := valuation_subring_matrix_transfer
  intro κ k s0 hs0 quad_eq_three_q e0_e2_identity transition_matrix_existence s hs hs1 pfaffian_as_determinant_of_submatrix
  have hw0 := boolean_component_weight 0 s0 hs0
  have hw := boolean_component_weight 0 s hs
  have norm_nonneg_z : z ≠ 0 := by
    intro h
    have e := valuation_z_equals_valuation_s hw0 hs0.2.1
    rw [h, Valuation.map_zero] at e
    exact ((Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr hs0.2.1)) e.symm
  have hκ : κ ≠ 0 := by
    intro h
    rw [h, map_zero, zero_mul, div_zero, zero_sub, Valuation.map_neg, Valuation.map_one] at transition_matrix_existence
    exact lt_irrefl _ transition_matrix_existence
  have hq : g / (algebraMap _ F κ * z ^ k) =
      g / (algebraMap _ F h_kappa_witness * z ^ product_le_c_m_sq_both_le_m) * (algebraMap _ F (h_kappa_witness / κ) * z ^ (product_le_c_m_sq_both_le_m - k)) := by
    have h1 : algebraMap _ F κ ≠ 0 := (_root_.map_ne_zero _).mpr hκ
    have h2 : algebraMap _ F h_kappa_witness ≠ 0 := (_root_.map_ne_zero _).mpr h_kappa_ge_one
    have h3 : z ^ k ≠ 0 := zpow_ne_zero _ norm_nonneg_z
    have h4 : z ^ product_le_c_m_sq_both_le_m ≠ 0 := zpow_ne_zero _ norm_nonneg_z
    rw [zpow_sub₀ norm_nonneg_z, map_div₀]
    field_simp
  have corollary_Q := from_membership s0 hs0 quad_eq_three_q e0_e2_identity
  have b_in_k0 : v 0 s0 (g / (algebraMap _ F h_kappa_witness * z ^ product_le_c_m_sq_both_le_m)) = 1 := by
    have := Valuation.map_eq_of_sub_lt (v 0 s0) (x := 1)
      (y := g / (algebraMap _ F h_kappa_witness * z ^ product_le_c_m_sq_both_le_m)) (by rw [Valuation.map_one]; exact corollary_Q)
    rwa [Valuation.map_one] at this
  have integral_valued_implies_bounded_denominator : v 0 s0 (algebraMap _ F (h_kappa_witness / κ) * z ^ (product_le_c_m_sq_both_le_m - k) - 1) < 1 := by
    have e : g / (algebraMap _ F h_kappa_witness * z ^ product_le_c_m_sq_both_le_m) *
        (algebraMap _ F (h_kappa_witness / κ) * z ^ (product_le_c_m_sq_both_le_m - k) - 1) =
        (g / (algebraMap _ F κ * z ^ k) - 1) - (g / (algebraMap _ F h_kappa_witness * z ^ product_le_c_m_sq_both_le_m) - 1) := by
      rw [hq]
      ring
    have e2 := congrArg (v 0 s0) e
    rw [Valuation.map_mul, b_in_k0, one_mul] at e2
    rw [e2, sub_eq_add_neg]
    refine Valuation.map_add_lt _ transition_matrix_existence ?_
    rw [Valuation.map_neg]
    exact corollary_Q
  have val_eq_2 := valuation_z_equals_valuation_s hw0 hs0.2.1
  have alg_map_ne_zero_2 : algebraMap _ F s0 ≠ 0 := (_root_.map_ne_zero _).mpr hs0.2.1
  have hj : product_le_c_m_sq_both_le_m - k = 0 := by
    rcases lt_trichotomy (product_le_c_m_sq_both_le_m - k) 0 with hneg | house_zero_eq_zero_house_function_and_theta_polynomials | hpos
    · exfalso
      obtain ⟨j, hj⟩ := Int.exists_eq_neg_ofNat hneg.le
      have hj0 : j ≠ 0 := by
        rintro rfl
        simp at hj
        omega
      have e : (algebraMap _ F (h_kappa_witness / κ) * z ^ (product_le_c_m_sq_both_le_m - k) - 1) * z ^ j =
          -aeval (z / algebraMap _ F s0) (C (s0 ^ j) * X ^ j - C (h_kappa_witness / κ)) := by
        rw [hj, zpow_neg, zpow_natCast]
        simp only [map_sub, map_mul, map_pow, aeval_C, aeval_X, div_pow]
        field_simp
        ring
      have hc := valuation_coeff_le_valuation_aeval hw0 (C (s0 ^ j) * X ^ j - C (h_kappa_witness / κ)) j (by
        rw [coeff_sub, coeff_C_mul_X_pow, if_pos rfl, coeff_C, if_neg hj0, sub_zero]
        exact pow_ne_zero _ hs0.2.1)
      rw [coeff_sub, coeff_C_mul_X_pow, if_pos rfl, coeff_C, if_neg hj0, sub_zero, map_pow,
        Valuation.map_pow, ← val_eq_2, ← Valuation.map_pow] at hc
      have e2 := congrArg (v 0 s0) e
      rw [Valuation.map_neg, Valuation.map_mul] at e2
      rw [← e2] at hc
      have h_val_cj_eq_cprime : v 0 s0 (z ^ j) ≠ 0 :=
        (Valuation.ne_zero_iff _).mpr (pow_ne_zero _ norm_nonneg_z)
      have := mul_le_mul' (le_of_lt integral_valued_implies_bounded_denominator) (le_refl (v 0 s0 (z ^ j)))
      rw [one_mul] at this
      have hle := le_antisymm this hc
      have h_coeff_eq_9 : v 0 s0 (algebraMap _ F (h_kappa_witness / κ) * z ^ (product_le_c_m_sq_both_le_m - k) - 1) = 1 := by
        have := mul_right_cancel₀ h_val_cj_eq_cprime (hle.trans (one_mul _).symm)
        exact this
      rw [h_coeff_eq_9] at integral_valued_implies_bounded_denominator
      exact lt_irrefl _ integral_valued_implies_bounded_denominator
    · exact house_zero_eq_zero_house_function_and_theta_polynomials
    · exfalso
      obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le hpos.le
      have hj0 : j ≠ 0 := by
        rintro rfl
        simp at hj
        omega
      have e : algebraMap _ F (h_kappa_witness / κ) * z ^ (product_le_c_m_sq_both_le_m - k) - 1 =
          aeval (z / algebraMap _ F s0) (C (h_kappa_witness / κ * s0 ^ j) * X ^ j - 1) := by
        rw [hj, zpow_natCast]
        simp only [map_sub, map_mul, map_pow, aeval_C, aeval_X, div_pow, map_one]
        field_simp
      have hc := valuation_coeff_le_valuation_aeval hw0 (C (h_kappa_witness / κ * s0 ^ j) * X ^ j - 1) 0 (by
        rw [coeff_sub, coeff_C_mul_X_pow, if_neg (Ne.symm hj0), coeff_one_zero]
        norm_num)
      rw [coeff_sub, coeff_C_mul_X_pow, if_neg (Ne.symm hj0), coeff_one_zero, zero_sub,
        map_neg, Valuation.map_neg, map_one, Valuation.map_one, ← e] at hc
      exact absurd integral_valued_implies_bounded_denominator (not_lt.mpr hc)
  rw [hj, zpow_zero, mul_one] at hq integral_valued_implies_bounded_denominator
  rw [← map_one (algebraMap (PadicAlgCl p) F), ← map_sub] at integral_valued_implies_bounded_denominator
  have hn : ‖h_kappa_witness / κ - 1‖ < 1 := by
    by_contra hcon
    have := valuation_large_norm_gives_ge_one hw0.1 hw0.2.1 (not_lt.mp hcon)
    exact absurd integral_valued_implies_bounded_denominator (not_lt.mpr this)
  have hqs : v 0 s (algebraMap _ F (h_kappa_witness / κ) - 1) < 1 := by
    rw [← map_one (algebraMap (PadicAlgCl p) F), ← map_sub]
    exact valuation_small_norm_gives_lt_one hw.1 hw.2.1 hn
  rw [hq]
  exact valuation_mul_close_to_one_approximation_valuation_bounds_3 _ (from_membership s hs hs1 pfaffian_as_determinant_of_submatrix) hqs

end approximation_valuation_bounds_2

theorem local_monomial_approximation_at_point {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : minimal_polynomial_condition_valuation_derivation_framework z c η Φ) {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    {u : PadicAlgCl p → Valuation F Γ} (boolean_component_weight : ∀ a ρ, good_sequence_properties c a ρ → valuation_conditions_valuation_uniqueness_convergence z η a ρ (v a ρ))
    (hu : ∀ a, stabilized_up_to_n c a → residue_conditions z η a (u a)) {a : PadicAlgCl p} (ha : stabilized_up_to_n c a)
    (g : F) (hg : g ≠ 0) : ∃ κ : PadicAlgCl p, κ ≠ 0 ∧ ∃ r : ℝ, 0 < r ∧
      (∀ ρ, good_sequence_properties c a ρ → ‖ρ‖ < r →
        v a ρ (g / (algebraMap _ F κ * (z - algebraMap _ F a) ^ valuation_int_part (u a g)) - 1) < 1) ∧
      u a (g / (algebraMap _ F κ * (z - algebraMap _ F a) ^ valuation_int_part (u a g)) - 1) < 1 := by
  exact approximation_valuation_bounds_2.existence_of_normalizing_constant hE boolean_component_weight hu ha g hg

theorem valuation_monotone_on_roots {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : minimal_polynomial_condition_valuation_derivation_framework z c η Φ) {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    {u : PadicAlgCl p → Valuation F Γ} (boolean_component_weight : ∀ a ρ, good_sequence_properties c a ρ → valuation_conditions_valuation_uniqueness_convergence z η a ρ (v a ρ))
    (hu : ∀ a, stabilized_up_to_n c a → residue_conditions z η a (u a)) (g : F)
    (hg : ∀ b, stabilized_up_to_n c b → u b g ≤ 1) {a ρ σ : PadicAlgCl p} (hρ : good_sequence_properties c a ρ) (hσ : good_sequence_properties c a σ)
    (sigma_lt_rho : ‖σ‖ ≤ ‖ρ‖) (opaque_X_property_from_group_data : c = 0 ∨ (‖σ‖ < ‖a‖ ∧ ‖ρ‖ ≤ ‖a‖)) : v a σ g ≤ v a ρ g := by
  exact approximation_valuation_bounds_2.valuation_monotone_via_u hE boolean_component_weight hu g hg hρ hσ sigma_lt_rho opaque_X_property_from_group_data

theorem exists_approximation_near_one {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : minimal_polynomial_condition_valuation_derivation_framework z c η Φ) {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    {u : PadicAlgCl p → Valuation F Γ} (boolean_component_weight : ∀ a ρ, good_sequence_properties c a ρ → valuation_conditions_valuation_uniqueness_convergence z η a ρ (v a ρ))
    (hu : ∀ a, stabilized_up_to_n c a → residue_conditions z η a (u a)) (g : F)
    (hg : g ≠ 0) {ρ : PadicAlgCl p} (hρ : good_sequence_properties c 0 ρ)
    (h0 : ∀ b, stabilized_up_to_n c b → ‖b‖ = ‖ρ‖ → valuation_int_part (u b g) = 0) : ∃ κ : PadicAlgCl p, κ ≠ 0 ∧ ∃ k : ℤ,
      v 0 ρ (g / (algebraMap _ F κ * z ^ k) - 1) < 1 := by
  have hc : c = 0 ∨ ‖c‖ < ‖ρ‖ := by
    right
    have h := hρ.2.2.2
    rwa [norm_zero, max_eq_right (norm_nonneg _)] at h
  obtain ⟨⟨κ, hκ, k, cubic_diophantine_bound_for_helper_fn⟩, -⟩ := approximation_valuation_bounds_2.uniform_monomial_approximation_on_annulus hE boolean_component_weight hu g hg
    (norm_pos_iff.mpr hρ.2.1) le_rfl hρ.2.2.1 hc (fun b hb h1 h2 => h0 b hb (le_antisymm h2 h1))
  exact ⟨κ, hκ, k, cubic_diophantine_bound_for_helper_fn ρ hρ le_rfl le_rfl⟩

theorem approximation_transfer_between_roots {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : minimal_polynomial_condition_valuation_derivation_framework z c η Φ) {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ}
    {u : PadicAlgCl p → Valuation F Γ} (boolean_component_weight : ∀ a ρ, good_sequence_properties c a ρ → valuation_conditions_valuation_uniqueness_convergence z η a ρ (v a ρ))
    (hu : ∀ a, stabilized_up_to_n c a → residue_conditions z η a (u a)) (g : F)
    (hg : g ≠ 0) {ρ σ : PadicAlgCl p} (hρ : good_sequence_properties c 0 ρ) (hσ : good_sequence_properties c 0 σ)
    (h0 : ∀ b, stabilized_up_to_n c b → min ‖ρ‖ ‖σ‖ ≤ ‖b‖ → ‖b‖ ≤ max ‖ρ‖ ‖σ‖ → valuation_int_part (u b g) = 0)
    {κ : PadicAlgCl p} {k : ℤ} (hk : v 0 ρ (g / (algebraMap _ F κ * z ^ k) - 1) < 1) :
    v 0 σ (g / (algebraMap _ F κ * z ^ k) - 1) < 1 := by
  have hc : c = 0 ∨ ‖c‖ < min ‖ρ‖ ‖σ‖ := by
    right
    have h1 := hρ.2.2.2
    have h2 := hσ.2.2.2
    rw [norm_zero, max_eq_right (norm_nonneg _)] at h1 h2
    exact lt_min h1 h2
  obtain ⟨-, pred_trace⟩ := approximation_valuation_bounds_2.uniform_monomial_approximation_on_annulus hE boolean_component_weight hu g hg
    (lt_min (norm_pos_iff.mpr hρ.2.1) (norm_pos_iff.mpr hσ.2.1)) min_le_max
    (max_lt hρ.2.2.1 hσ.2.2.1) hc h0
  exact pred_trace κ k ρ hρ (min_le_left _ _) (le_max_left _ _) hk σ hσ (min_le_right _ _)
    (le_max_right _ _)

theorem approximation_valuation_bounds_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : minimal_polynomial_condition_valuation_derivation_framework z c η Φ)
    {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ} {u : PadicAlgCl p → Valuation F Γ}
    (boolean_component_weight : ∀ a ρ, good_sequence_properties c a ρ → valuation_conditions_valuation_uniqueness_convergence z η a ρ (v a ρ)) (hu : ∀ a, stabilized_up_to_n c a → residue_conditions z η a (u a)) (h : F) (hh : h ≠ 0) (h0 : ∀ a, stabilized_up_to_n c a → valuation_int_part (u a h) = 0) :
    ∃ κ : PadicAlgCl p, κ ≠ 0 ∧ ∃ k : ℤ,
      (∀ a ρ, good_sequence_properties c a ρ → v a ρ (h / (algebraMap _ F κ * z ^ k) - 1) < 1) ∧
      ∀ a, stabilized_up_to_n c a → ∃ t : PadicAlgCl p, ‖t‖ < 1 ∧
        u a (h / (algebraMap _ F κ * z ^ k) - 1 - algebraMap _ F t) < 1 := by
  have v1 : ∀ (w : Valuation F Γ) (x : F), w (x - 1) < 1 → w x = 1 := by
    intro w x hx
    have := w.map_add_eq_of_lt_left (x := 1) (y := x - 1) (by rwa [w.map_one])
    rwa [add_sub_cancel, w.map_one] at this
  have hι : ∀ t : PadicAlgCl p, t ≠ 0 → algebraMap _ F t ≠ 0 := fun t ht =>
    (_root_.map_ne_zero _).mpr ht
  have nonunit_shift_preserves_nonunit : ∀ b, stabilized_up_to_n c b → ∀ t : PadicAlgCl p, t ≠ 0 → u b (algebraMap _ F t) = 1 := fun b hb t ht =>
    valuation_eq_one_from_vanishing ((Valuation.ne_zero_iff _).mpr (hι t ht)) ((hu b hb).1.1 _) ((hu b hb).1.2 t)
  have frobenius_good_unit_preserved : ∀ b, stabilized_up_to_n c b → b ≠ 0 → u b z = 1 := by
    intro b hb corollary_Q
    have kernel_nonzero_3 : u b (z - algebraMap _ F b) ≠ 0 := by
      intro h1
      have := (hu b hb).2.1
      rw [h1] at this
      simp [valuation_int_part] at this
    have hlt := valuation_lt_one_from_positive kernel_nonzero_3 ((hu b hb).1.1 _) (by rw [(hu b hb).2.1]; exact one_pos)
    rw [← nonunit_shift_preserves_nonunit b hb b corollary_Q] at hlt
    have := (u b).map_add_eq_of_lt_left (x := algebraMap _ F b) (y := z - algebraMap _ F b) hlt
    rwa [add_sub_cancel, nonunit_shift_preserves_nonunit b hb b corollary_Q] at this
  have hzρ : ∀ ρ, good_sequence_properties c 0 ρ → v 0 ρ z = v 0 ρ (algebraMap _ F ρ) := by
    intro ρ hρ
    have := (boolean_component_weight 0 ρ hρ).2.2.1 X
    rw [aeval_X, support_X, Finset.sup_singleton, coeff_X_one, map_one, map_one, map_zero,
      sub_zero, Valuation.map_div, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).mpr (hι ρ hρ.2.1))]
      at this
    exact this
  have hz : z ≠ 0 := by
    obtain ⟨product_triple_homomorphism, h_delta_bound_4⟩ := exists_rho_for_small_c (p := p) hE.thin
    intro norm_nonneg_z
    have := hzρ product_triple_homomorphism h_delta_bound_4
    rw [norm_nonneg_z, map_zero] at this
    exact (Valuation.ne_zero_iff _).mpr (hι product_triple_homomorphism h_delta_bound_4.2.1) this.symm
  obtain ⟨product_triple_homomorphism, h_delta_bound_4⟩ := exists_rho_for_small_c (p := p) hE.thin
  obtain ⟨κ, hκ, k, hk⟩ := exists_approximation_near_one hE boolean_component_weight hu h hh h_delta_bound_4 (fun b hb _ => h0 b hb)
  have cubic_diophantine_bound_for_helper_fn : ∀ ρ, good_sequence_properties c 0 ρ → v 0 ρ (h / (algebraMap _ F κ * z ^ k) - 1) < 1 :=
    fun ρ hρ => approximation_transfer_between_roots hE boolean_component_weight hu h hh h_delta_bound_4 hρ (fun b hb _ _ => h0 b hb) hk
  have transition_matrix_existence : c = 0 → k = 0 := by
    intro hc
    have h_analytic_closure : stabilized_up_to_n c 0 := ⟨by simp, Or.inl hc⟩
    obtain ⟨κ', hκ', r, hr, hg, -⟩ := local_monomial_approximation_at_point hE boolean_component_weight hu h_analytic_closure h hh
    rw [h0 0 h_analytic_closure, zpow_zero, mul_one] at hg
    have key : ∀ ρ : PadicAlgCl p, ρ ≠ 0 → ‖ρ‖ < min r 1 → ‖κ'‖ = ‖κ‖ * ‖ρ‖ ^ k := by
      intro ρ h_delta_bound_4 hρr
      have hA : good_sequence_properties c 0 ρ := ⟨Or.inr rfl, h_delta_bound_4, lt_of_lt_of_le hρr (min_le_right _ _),
        by simp [hc, norm_pos_iff.mpr h_delta_bound_4]⟩
      have e1 := v1 _ _ (hg ρ hA (lt_of_lt_of_le hρr (min_le_left _ _)))
      have e2 := v1 _ _ (cubic_diophantine_bound_for_helper_fn ρ hA)
      rw [Valuation.map_div, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).mpr (hι κ' hκ'))] at e1
      rw [Valuation.map_div, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).mpr
        (mul_ne_zero (hι κ hκ) (zpow_ne_zero _ hz)))] at e2
      rw [e1, map_mul, map_zpow₀, hzρ ρ hA, ← map_zpow₀, ← map_mul, ← map_zpow₀ (algebraMap _ F),
        ← map_mul] at e2
      have ratio_bilinear_derivation_difference := congrArg log_cubed_bound e2
      rw [(boolean_component_weight 0 ρ hA).2.1, (boolean_component_weight 0 ρ hA).2.1, norm_mul, norm_zpow] at ratio_bilinear_derivation_difference
      exact Real.log_injOn_pos (norm_pos_iff.mpr hκ')
        (mul_pos (norm_pos_iff.mpr hκ) (zpow_pos (norm_pos_iff.mpr h_delta_bound_4) _)) ratio_bilinear_derivation_difference
    obtain ⟨product_triple_le, witness_exists_3, h1b⟩ := NormedField.exists_norm_lt (PadicAlgCl p) (lt_min hr one_pos)
    obtain ⟨rho_eq_s_on_G2, h_abs_bound_2, h2b⟩ := NormedField.exists_norm_lt (PadicAlgCl p) witness_exists_3
    have product_le_c_m_sq_both_le_m := key product_triple_le (norm_pos_iff.mp witness_exists_3) h1b
    have product_le_c_m_sq_one_le_cm := key rho_eq_s_on_G2 (norm_pos_iff.mp h_abs_bound_2) (lt_trans h2b h1b)
    rw [product_le_c_m_sq_both_le_m] at product_le_c_m_sq_one_le_cm
    have product_le_c_m_sq_one_le_cm_sym : ‖product_triple_le‖ ^ k = ‖rho_eq_s_on_G2‖ ^ k := mul_left_cancel₀ (norm_ne_zero_iff.mpr hκ) product_le_c_m_sq_one_le_cm
    by_contra from_membership
    exact absurd ((zpow_left_inj₀ witness_exists_3.le h_abs_bound_2.le from_membership).mp product_le_c_m_sq_one_le_cm_sym) (ne_of_gt h2b)
  have hf : ∀ b, stabilized_up_to_n c b → u b (h / (algebraMap _ F κ * z ^ k)) = 1 := by
    intro b hb
    have select_local_pick_structure : u b h = 1 :=
      valuation_eq_one_from_vanishing ((Valuation.ne_zero_iff _).mpr hh) ((hu b hb).1.1 _) (h0 b hb)
    have u_ne_zero_3 : u b z ^ k = 1 := by
      by_cases corollary_Q : b = 0
      · have hc : c = 0 := by
          rcases hb.2 with hc | hc
          · exact hc
          · rw [corollary_Q, norm_zero] at hc
            exact absurd hc (not_lt.mpr (norm_nonneg _))
        rw [transition_matrix_existence hc, zpow_zero]
      · rw [frobenius_good_unit_preserved b hb corollary_Q, one_zpow]
    rw [map_div₀, map_mul, map_zpow₀, select_local_pick_structure, nonunit_shift_preserves_nonunit b hb κ hκ, u_ne_zero_3, mul_one, div_one]
  have hdisc : ∀ a ρ, good_sequence_properties c a ρ → v a ρ (h / (algebraMap _ F κ * z ^ k) - 1) < 1 := by
    intro a ρ ha
    by_cases ball_image_subset : ‖a‖ ≤ ‖ρ‖
    · have hA : good_sequence_properties c 0 ρ := ⟨Or.inr rfl, ha.2.1, ha.2.2.1, by
        rw [norm_zero, max_eq_right (norm_nonneg _)]
        exact lt_of_lt_of_le ha.2.2.2 (max_le ball_image_subset le_rfl)⟩
      rw [valuation_uniqueness_under_conditions hE ha hA rfl (by simpa using ball_image_subset) (boolean_component_weight a ρ ha) (boolean_component_weight 0 ρ hA)]
      exact cubic_diophantine_bound_for_helper_fn ρ hA
    · rw [not_le] at ball_image_subset
      have kernel_nonzero_3 : a ≠ 0 := by
        rintro rfl
        rw [norm_zero] at ball_image_subset
        exact absurd ball_image_subset (not_lt.mpr (norm_nonneg _))
      have ha0 : stabilized_up_to_n c a := ha.1.resolve_right kernel_nonzero_3
      have hca : ‖c‖ < ‖a‖ := by
        rcases ha0.2 with hc | hc
        · rw [hc, norm_zero]
          exact norm_pos_iff.mpr kernel_nonzero_3
        · exact hc
      have hAa : good_sequence_properties c a a := ⟨Or.inl ha0, kernel_nonzero_3, ha0.1, by rwa [max_self]⟩
      have h_poly_coeff_nonneg : good_sequence_properties c 0 a := ⟨Or.inr rfl, kernel_nonzero_3, ha0.1, by
        rw [norm_zero, max_eq_right (norm_nonneg _)]
        exact hca⟩
      have hmax := valuation_monotone_on_roots hE boolean_component_weight hu (h / (algebraMap _ F κ * z ^ k) - 1)
        (fun b hb => le_trans (Valuation.map_sub _ _ _) (by rw [hf b hb, map_one, max_self]))
        hAa ha ball_image_subset.le (Or.inr ⟨ball_image_subset, le_rfl⟩)
      rw [valuation_uniqueness_under_conditions hE hAa h_poly_coeff_nonneg rfl (by simp) (boolean_component_weight a a hAa) (boolean_component_weight 0 a h_poly_coeff_nonneg)] at hmax
      exact lt_of_le_of_lt hmax (cubic_diophantine_bound_for_helper_fn a h_poly_coeff_nonneg)
  refine ⟨κ, hκ, k, hdisc, ?_⟩
  intro a ha
  have rational_in_zmultiples_implies_zero : h / (algebraMap _ F κ * z ^ k) ≠ 0 :=
    div_ne_zero hh (mul_ne_zero (hι κ hκ) (zpow_ne_zero _ hz))
  have specialized_chart_implication : valuation_int_part (u a (h / (algebraMap _ F κ * z ^ k))) = 0 := by
    rw [hf a ha]
    exact valuation_one_is_zero_valuation_uniqueness_convergence
  obtain ⟨κ', hκ', r, hr, coeff_eval_eq, hgu⟩ := local_monomial_approximation_at_point hE boolean_component_weight hu ha _ rational_in_zmultiples_implies_zero
  rw [specialized_chart_implication, zpow_zero, mul_one] at coeff_eval_eq hgu
  obtain ⟨ρ, rho_cont_diff, h_pow_bound_3⟩ := NormedField.exists_norm_lt (PadicAlgCl p) (lt_min hr one_pos)
  have h_delta_bound_4 : ρ ≠ 0 := norm_pos_iff.mp rho_cont_diff
  have hA : good_sequence_properties c a ρ := ⟨Or.inl ha, h_delta_bound_4, lt_of_lt_of_le h_pow_bound_3 (min_le_right _ _), by
    rcases ha.2 with hc | hc
    · rw [hc, norm_zero]
      exact lt_of_lt_of_le rho_cont_diff (le_max_right _ _)
    · exact lt_of_lt_of_le hc (le_max_left _ _)⟩
  have e1 := coeff_eval_eq ρ hA (lt_of_lt_of_le h_pow_bound_3 (min_le_left _ _))
  have e2 := hdisc a ρ hA
  have hvf := v1 _ _ e2
  have h_vanishing_2 : v a ρ (algebraMap _ F κ') = 1 := by
    have ratio_bilinear_derivation_difference := v1 _ _ e1
    rw [Valuation.map_div, hvf, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).mpr (hι κ' hκ'))]
      at ratio_bilinear_derivation_difference
    exact ratio_bilinear_derivation_difference.symm
  have fiber_product_construction : h / (algebraMap _ F κ * z ^ k) - algebraMap _ F κ' =
      algebraMap _ F κ' * (h / (algebraMap _ F κ * z ^ k) / algebraMap _ F κ' - 1) := by
    field_simp [hι κ' hκ']
  refine ⟨κ' - 1, ?_, ?_⟩
  · by_cases ht : κ' - 1 = 0
    · rw [ht, norm_zero]
      exact one_pos
    have hlt : v a ρ (algebraMap _ F (κ' - 1)) < 1 := by
      have bounded_rational_projection_from_linear_map : algebraMap _ F (κ' - 1) = (h / (algebraMap _ F κ * z ^ k) - 1) -
          (h / (algebraMap _ F κ * z ^ k) - algebraMap _ F κ') := by
        rw [map_sub, map_one]
        ring
      rw [bounded_rational_projection_from_linear_map]
      apply Valuation.map_sub_lt _ e2
      rw [fiber_product_construction, map_mul, h_vanishing_2, one_mul]
      exact e1
    have hn : v a ρ (algebraMap _ F (κ' - 1)) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hι _ ht)
    rw [valuation_lt_one_iff_log_negative hn ((boolean_component_weight a ρ hA).1 _), (boolean_component_weight a ρ hA).2.1] at hlt
    exact (Real.log_neg_iff (norm_pos_iff.mpr ht)).mp hlt
  · have bounded_height_and_index_main_implication : h / (algebraMap _ F κ * z ^ k) - 1 - algebraMap _ F (κ' - 1) =
        h / (algebraMap _ F κ * z ^ k) - algebraMap _ F κ' := by
      rw [map_sub, map_one]
      ring
    rw [bounded_height_and_index_main_implication, fiber_product_construction, map_mul, nonunit_shift_preserves_nonunit a ha κ' hκ', one_mul]
    exact hgu

theorem gamma_decomposition_formula_valuation_uniqueness_convergence_3 {γ : Γ} (h0 : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (log_cubed_bound γ, -valuation_int_part γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe,
    neg_neg]
  rfl

theorem valuation_of_one_is_zero_valuation_uniqueness_convergence : valuation_int_part (1 : Γ) = 0 := by
  have h : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [h]
  simp only [valuation_int_part, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe]
  rfl

theorem valuation_mul_additive_valuation_uniqueness_convergence {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : valuation_int_part (x * y) = valuation_int_part x + valuation_int_part y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [valuation_int_part, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe, toAdd_mul,
    ofLex_add, Prod.snd_add]
  ring

theorem valuation_inv_negation (x : Γ) : valuation_int_part x⁻¹ = -valuation_int_part x := by
  by_cases hx : x = 0
  · subst hx
    simp [valuation_int_part]
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rw [← WithZero.coe_inv]
  simp only [valuation_int_part, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe, toAdd_inv,
    ofLex_neg, Prod.snd_neg, neg_neg]

theorem valuation_pow_multiplication {x : Γ} (hx : x ≠ 0) (n : ℕ) : valuation_int_part (x ^ n) = n * valuation_int_part x := by
  induction n with
  | zero => simp [valuation_of_one_is_zero_valuation_uniqueness_convergence]
  | succ n ih =>
    rw [pow_succ, valuation_mul_additive_valuation_uniqueness_convergence (pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

theorem gamma_eq_one_of_trivial_valuation {γ : Γ} (h0 : γ ≠ 0) (hl : log_cubed_bound γ = 0) (ho : valuation_int_part γ = 0) : γ = 1 := by
  rw [gamma_decomposition_formula_valuation_uniqueness_convergence_3 h0, hl, ho, neg_zero]
  rfl

theorem gamma_less_than_one_positive_valuation {γ : Γ} (h0 : γ ≠ 0) (hl : log_cubed_bound γ = 0) (ho : 0 < valuation_int_part γ) : γ < 1 := by
  rw [gamma_decomposition_formula_valuation_uniqueness_convergence_3 h0, hl]
  have h1 : (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [h1, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_ofAdd, toAdd_ofAdd,
    Prod.Lex.toLex_lt_toLex]
  right
  exact ⟨rfl, by simp only; omega⟩

theorem valuation_separation_distinct_roots {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z η : F} {a b : PadicAlgCl p} {u : Valuation F Γ} (hu : residue_conditions z η b u) (hab : a ≠ b) :
    u (z - algebraMap _ F a) = 1 := by
  have h1 : u (algebraMap _ F (b - a)) = 1 := by
    apply gamma_eq_one_of_trivial_valuation
    · exact (Valuation.ne_zero_iff u).mpr ((_root_.map_ne_zero _).mpr (sub_ne_zero.mpr hab.symm))
    · exact hu.1.1 _
    · exact hu.1.2 _
  have h0 : u (z - algebraMap _ F b) ≠ 0 := by
    intro h
    have h2 := hu.2.1
    rw [h] at h2
    simp [valuation_int_part] at h2
  have h2 : u (z - algebraMap _ F b) < 1 :=
    gamma_less_than_one_positive_valuation h0 (hu.1.1 _) (by rw [hu.2.1]; norm_num)
  have h3 : z - algebraMap _ F a = algebraMap _ F (b - a) + (z - algebraMap _ F b) := by
    rw [map_sub]
    ring
  rw [h3, Valuation.map_add_eq_of_lt_left _ (by rw [h1]; exact h2), h1]

theorem rational_function_approximation_valuation_uniqueness_convergence {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : minimal_polynomial_condition_valuation_derivation_framework z c η Φ)
    {v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ} {u : PadicAlgCl p → Valuation F Γ}
    (boolean_component_weight : ∀ a ρ, good_sequence_properties c a ρ → valuation_conditions_valuation_uniqueness_convergence z η a ρ (v a ρ)) (hu : ∀ a, stabilized_up_to_n c a → residue_conditions z η a (u a))
    (hfin : ∀ g : F, g ≠ 0 → {a | stabilized_up_to_n c a ∧ valuation_int_part (u a g) ≠ 0}.Finite)
    (hunit : ∀ h : F, h ≠ 0 → (∀ a, stabilized_up_to_n c a → valuation_int_part (u a h) = 0) →
      ∃ κ : PadicAlgCl p, κ ≠ 0 ∧ ∃ k : ℤ,
      (∀ a ρ, good_sequence_properties c a ρ → v a ρ (h / (algebraMap _ F κ * z ^ k) - 1) < 1) ∧
      ∀ a, stabilized_up_to_n c a → ∃ t : PadicAlgCl p, ‖t‖ < 1 ∧
        u a (h / (algebraMap _ F κ * z ^ k) - 1 - algebraMap _ F t) < 1) :
    ∀ g, g ≠ 0 → ∃ P Q : (PadicAlgCl p)[X],
      (∀ a ρ, good_sequence_properties c a ρ → v a ρ (g * aeval z Q / aeval z P - 1) < 1) ∧
      ∀ a, stabilized_up_to_n c a → ∃ t : PadicAlgCl p, ‖t‖ < 1 ∧
        u a (g * aeval z Q / aeval z P - 1 - algebraMap _ F t) < 1 := by
  intro g hg
  have hz : ∀ a : PadicAlgCl p, z - algebraMap _ F a ≠ 0 := fun a h =>
    hE.free (by rw [sub_eq_zero.mp h]; exact isAlgebraic_algebraMap a)
  have h_bound_21 : z ≠ 0 := hE.free.ne_zero
  let S := (hfin g hg).toFinset
  let P0 : (PadicAlgCl p)[X] := ∏ a ∈ S, (X - C a) ^ (valuation_int_part (u a g)).toNat
  let vandermonde_and_nonvanishing : (PadicAlgCl p)[X] := ∏ a ∈ S, (X - C a) ^ (-valuation_int_part (u a g)).toNat
  have hP0 : aeval z P0 = ∏ a ∈ S, (z - algebraMap _ F a) ^ (valuation_int_part (u a g)).toNat := by
    simp [P0, map_prod]
  have h_log_height_nonneg_2 : aeval z vandermonde_and_nonvanishing = ∏ a ∈ S, (z - algebraMap _ F a) ^ (-valuation_int_part (u a g)).toNat := by
    simp [vandermonde_and_nonvanishing, map_prod]
  have aeval_nonzero_2 : aeval z P0 ≠ 0 := by
    rw [hP0]
    exact Finset.prod_ne_zero_iff.mpr fun a _ => pow_ne_zero _ (hz a)
  have h_aeval_nonzero : aeval z vandermonde_and_nonvanishing ≠ 0 := by
    rw [h_log_height_nonneg_2]
    exact Finset.prod_ne_zero_iff.mpr fun a _ => pow_ne_zero _ (hz a)
  have hfac : ∀ b, stabilized_up_to_n c b → ∀ n : PadicAlgCl p → ℕ, (b ∉ S → n b = 0) →
      u b (∏ a ∈ S, (z - algebraMap _ F a) ^ n a) = u b (z - algebraMap _ F b) ^ n b := by
    intro b hb n hn
    rw [map_prod, Finset.prod_eq_single b]
    · rw [map_pow]
    · intro a _ hab
      rw [map_pow, valuation_separation_distinct_roots (hu b hb) hab, one_pow]
    · intro h_lin_indep
      rw [hn h_lin_indep, pow_zero, map_one]
  set hq := g * aeval z vandermonde_and_nonvanishing / aeval z P0 with hq_def
  have zero_character_bounded_denominator : hq ≠ 0 := div_ne_zero (mul_ne_zero hg h_aeval_nonzero) aeval_nonzero_2
  have specialized_chart_implication : ∀ b, stabilized_up_to_n c b → valuation_int_part (u b hq) = 0 := by
    intro b hb
    have h_lin_indep : b ∉ S → valuation_int_part (u b g) = 0 := fun h_lin_indep => by
      by_contra kernel_nonzero_3
      exact h_lin_indep ((hfin g hg).mem_toFinset.mpr ⟨hb, kernel_nonzero_3⟩)
    have hπ : u b (z - algebraMap _ F b) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hz b)
    have h_level_bound : valuation_int_part (u b (z - algebraMap _ F b)) = 1 := (hu b hb).2.1
    have hg0 : u b g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
    rw [hq_def, Valuation.map_div, Valuation.map_mul, hP0, h_log_height_nonneg_2,
      hfac b hb (fun a => (valuation_int_part (u a g)).toNat) (fun h => by simp [h_lin_indep h]),
      hfac b hb (fun a => (-valuation_int_part (u a g)).toNat) (fun h => by simp [h_lin_indep h]), div_eq_mul_inv,
      valuation_mul_additive_valuation_uniqueness_convergence (mul_ne_zero hg0 (pow_ne_zero _ hπ)) (inv_ne_zero (pow_ne_zero _ hπ)),
      valuation_mul_additive_valuation_uniqueness_convergence hg0 (pow_ne_zero _ hπ), valuation_inv_negation, valuation_pow_multiplication hπ,
      valuation_pow_multiplication hπ, h_level_bound]
    omega
  obtain ⟨κ, hκ, k, h1, h2⟩ := hunit hq zero_character_bounded_denominator specialized_chart_implication
  refine ⟨C κ * X ^ k.toNat * P0, vandermonde_and_nonvanishing * X ^ (-k).toNat, ?_⟩
  have h_nonneg_expression : algebraMap _ F κ ≠ 0 := (_root_.map_ne_zero _).mpr hκ
  have null_space_span_bound_bounded_integral_element : z ^ k = z ^ k.toNat / z ^ (-k).toNat := by
    have hk : k = (k.toNat : ℤ) - ((-k).toNat : ℤ) := by omega
    conv_lhs => rw [hk]
    rw [zpow_sub₀ h_bound_21, zpow_natCast, zpow_natCast]
  have key : g * aeval z (vandermonde_and_nonvanishing * X ^ (-k).toNat) / aeval z (C κ * X ^ k.toNat * P0) =
      hq / (algebraMap _ F κ * z ^ k) := by
    rw [null_space_span_bound_bounded_integral_element, hq_def]
    simp only [map_mul, map_pow, aeval_X, aeval_C]
    field_simp
  rw [key]
  exact ⟨h1, h2⟩

end valuation_uniqueness_convergence

theorem valuation_uniqueness_convergence : valid_index_config := by
  intro p _ F _ _ D z c η Φ hE
  obtain ⟨product_triple_homomorphism, h_delta_bound_4⟩ := valuation_uniqueness_convergence.exists_rho_for_small_c (p := p) hE.thin
  let v : PadicAlgCl p → PadicAlgCl p → Valuation F Γ := fun a ρ =>
    if h : good_sequence_properties c a ρ then Classical.choose (valuation_uniqueness_convergence.padic_absolute_value_extensions hE h)
    else Classical.choose (valuation_uniqueness_convergence.padic_absolute_value_extensions hE h_delta_bound_4)
  have boolean_component_weight : ∀ a ρ, good_sequence_properties c a ρ → valuation_uniqueness_convergence.valuation_conditions_valuation_uniqueness_convergence z η a ρ (v a ρ) := fun a ρ h => by
    simp only [v, dif_pos h]
    exact Classical.choose_spec (valuation_uniqueness_convergence.padic_absolute_value_extensions hE h)
  have cons_le_sum_pairs : ∀ a ρ, ¬ good_sequence_properties c a ρ → v a ρ = v 0 product_triple_homomorphism := fun a ρ h => by
    simp only [v, dif_neg h, dif_pos h_delta_bound_4]
  let u : PadicAlgCl p → Valuation F Γ := fun a =>
    if h : stabilized_up_to_n c a then Classical.choose (valuation_uniqueness_convergence.valuation_existence_from_approximation_data hE h) else v 0 product_triple_homomorphism
  have hu : ∀ a, stabilized_up_to_n c a → valuation_uniqueness_convergence.residue_conditions z η a (u a) := fun a h => by
    simp only [u, dif_pos h]
    exact Classical.choose_spec (valuation_uniqueness_convergence.valuation_existence_from_approximation_data hE h)
  refine ⟨{
      v := v
      u := u
      thin := hE.thin
      real := ?_
      «norm» := ?_
      iterated_derivation_evaluation := fun a ρ h P => (boolean_component_weight a ρ h).2.2.1 P
      T_r_determine_point := fun a ρ b σ ha hb hr hab =>
        valuation_uniqueness_convergence.valuation_uniqueness_under_conditions hE ha hb hr hab (boolean_component_weight a ρ ha) (boolean_component_weight b σ hb)
      place := fun a h => ⟨(hu a h).1, (hu a h).2.1⟩
      split := valuation_uniqueness_convergence.rational_function_approximation_valuation_uniqueness_convergence hE boolean_component_weight hu (fun g hg => valuation_uniqueness_convergence.finite_nonvanishing_valuation_set hE hu g hg)
        (fun h hh h0 => valuation_uniqueness_convergence.approximation_valuation_bounds_2 hE boolean_component_weight hu h hh h0)
      dense := fun a ρ h => valuation_uniqueness_convergence.dense_rational_approximation hE h (boolean_component_weight a ρ h)
      realized_L_lipschitz := fun a ρ h => valuation_uniqueness_convergence.derivation_rho_valuation_bound hE h (boolean_component_weight a ρ h) D }, ?_⟩
  · intro a ρ g
    by_cases h : good_sequence_properties c a ρ
    · exact (boolean_component_weight a ρ h).1 g
    · rw [cons_le_sum_pairs a ρ h]
      exact (boolean_component_weight 0 product_triple_homomorphism h_delta_bound_4).1 g
  · intro a ρ t
    by_cases h : good_sequence_properties c a ρ
    · exact (boolean_component_weight a ρ h).2.1 t
    · rw [cons_le_sum_pairs a ρ h]
      exact (boolean_component_weight 0 product_triple_homomorphism h_delta_bound_4).2.1 t
  · exact ⟨fun a ρ h => (boolean_component_weight a ρ h).2.2.2, fun a h => (hu a h).2.2,
      fun a u' t ha hu' h1 ht h2 g => valuation_uniqueness_convergence.padic_valuation_agreement_on_all hE ha hu' h1 ht h2 (hu a ha) g⟩

end bounded_height_framework.valuation_derivation_framework
