module
public import Proofs.weighted_inequality_algebra
public import Proofs.jacobian_nonvanishing
public import Proofs.valuation_ring_hom_properties
public import Proofs.height_valuation_bounds_3

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
namespace height_function_valuation_bounds
open NumberField Module MvPolynomial bounded_height_framework.V transcendence_degree_linear_independence

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : gluing_data_structure_derivation_height_main ρ}
  {K : Type} [Field K] [Algebra k K]

def def_height_function_height_function_valuation_bounds (ξ : Fin (r + 1) → K) (b : Fin (r + 1)) {ι' : Type} (τ : ι' → MvPolynomial (Fin (r + 1)) k) :
    ∀ (F : Type) [Field F] [NumberField F], pointed_stalk_hom K F → ℝ → Prop :=
  fun F _ _ z t => ∃ T : Finset (FinitePlace F), (∀ w ∈ T, ∀ l, w (z.val (ξ l / ξ b)) ≤ 1) ∧
    t = ∑ w ∈ T, -Real.log (⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (τ i))))

private theorem log_bound_nonneg_height_function_valuation_bounds {x c : ℝ} (hx : 0 ≤ x) (hxc : x ≤ c) (hc : 1 ≤ c) :
    0 ≤ -Real.log x + Real.log c := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, Real.log_zero]
    linarith [Real.log_nonneg hc]
  · linarith [Real.log_le_log h hxc]

private theorem log_ratio_bound_height_function_valuation_bounds {ν ν' c : ℝ} (hν : 0 ≤ ν) (hνν' : ν ≤ ν') (h : ν' ≤ c * ν) (hc : 1 ≤ c) :
    -Real.log ν ≤ -Real.log ν' + Real.log c := by
  rcases hν.eq_or_lt with h0 | hpos
  · rw [← h0] at h hνν' ⊢
    have : ν' = 0 := le_antisymm (by simpa using h) hνν'
    rw [this, Real.log_zero]
    linarith [Real.log_nonneg hc]
  · have h_nu_prime_pos : 0 < ν' := hpos.trans_le hνν'
    have := Real.log_le_log h_nu_prime_pos h
    rw [Real.log_mul (by linarith) hpos.ne'] at this
    linarith

private theorem log_product_bound_height_function_valuation_bounds {ν h_upper_bound_8 c_upper_bound c : ℝ} (hν : 0 ≤ ν) (hf : ν ≤ h_upper_bound_8) (hg : ν ≤ c_upper_bound)
    (hfg : h_upper_bound_8 * c_upper_bound ≤ c * ν) (hfc : h_upper_bound_8 ≤ c) (alg_elem_in_bot_over_alg_closed : c_upper_bound ≤ c) (hc : 1 ≤ c) :
    -Real.log ν ≤ -Real.log h_upper_bound_8 + -Real.log c_upper_bound + Real.log c := by
  rcases hν.eq_or_lt with h0 | hpos
  · rw [← h0] at hf hg hfg ⊢
    have k_nonneg : h_upper_bound_8 * c_upper_bound = 0 := le_antisymm (by simpa using hfg) (mul_nonneg hf hg)
    rw [Real.log_zero]
    rcases mul_eq_zero.1 k_nonneg with h | h
    · rw [h, Real.log_zero]
      linarith [log_bound_nonneg_height_function_valuation_bounds hg alg_elem_in_bot_over_alg_closed hc]
    · rw [h, Real.log_zero]
      linarith [log_bound_nonneg_height_function_valuation_bounds hf hfc hc]
  · have h1 := Real.log_le_log (mul_pos (hpos.trans_le hf) (hpos.trans_le hg)) hfg
    rw [Real.log_mul (hpos.trans_le hf).ne' (hpos.trans_le hg).ne', Real.log_mul (by linarith) hpos.ne'] at h1
    linarith

private theorem option_sup_decompose {ι' : Type} [Finite ι'] (h : Option ι' → ℝ) (h0 : ∀ o, 0 ≤ h o) :
    ⨆ o, h o = max (h none) (⨆ i, h (some i)) := by
  apply le_antisymm
  · refine ciSup_le fun o => ?_
    cases o with
    | none => exact le_max_left _ _
    | some i => exact (le_ciSup (f := fun i => h (some i)) (Set.finite_range _).bddAbove i).trans (le_max_right _ _)
  · exact max_le (le_ciSup (Set.finite_range h).bddAbove none)
      (Real.iSup_le (fun i => le_ciSup (Set.finite_range h).bddAbove (some i)) (Real.iSup_nonneg fun o => h0 o))

theorem exists_uniform_denominator [NumberField k] (S : Finset (MvPolynomial (Fin (r + 1)) k)) :
    ∃ R : ℕ, 0 < R ∧ ∀ (F : Type) [Field F] [NumberField F] (χ : k →+* F) (w : FinitePlace F),
      ∀ p ∈ S, ∀ m, w ((R : F) * χ (p.coeff m)) ≤ 1 := by
  classical
  obtain ⟨R, hR, h⟩ := uniform_denominator_exists_height_function_valuation_bounds (S.biUnion fun p => p.support.image p.coeff)
  refine ⟨R, hR, fun F _ _ χ w p hp m => ?_⟩
  by_cases hm : m ∈ p.support
  · exact h F χ w _ (Finset.mem_biUnion.2 ⟨p, hp, Finset.mem_image.2 ⟨m, hm, rfl⟩⟩)
  · rw [MvPolynomial.notMem_support_iff.1 hm, map_zero, mul_zero, map_zero]
    exact zero_le_one

private theorem finite_place_val_sum_product_bound {F : Type} [Field F] [NumberField F] {z : pointed_stalk_hom K F}
    (hk : ∀ c : k, algebraMap k K c ∈ z.A) {y : Fin (r + 1) → K} (hy : ∀ l, y l ∈ z.A) (w : FinitePlace F)
    (R : ℕ) {ι' : Type} [Fintype ι'] (a τ : ι' → MvPolynomial (Fin (r + 1)) k)
    (ha : ∀ i m, w ((R : F) * ring_hom_of_val z hk ((a i).coeff m)) ≤ 1) (hw : ∀ l, w (z.val (y l)) ≤ 1) :
    w (R : F) * w (∑ i, z.val (aeval y (a i)) * z.val (aeval y (τ i))) ≤ ⨆ i, w (z.val (aeval y (τ i))) := by
  rw [← map_mul, Finset.mul_sum]
  refine number_theoretic_property_implies_schwarz_lemma.finite_place_sum_le_bound w _ _ (Real.iSup_nonneg fun i => apply_nonneg w _) fun i _ => ?_
  rw [← mul_assoc, map_mul, map_mul]
  have h1 := finite_place_bound_on_aeval hk hy w R (a i) (ha i) hw
  have h2 : w (z.val (aeval y (τ i))) ≤ ⨆ i, w (z.val (aeval y (τ i))) :=
    le_ciSup (f := fun i => w (z.val (aeval y (τ i)))) (Set.finite_range _).bddAbove i
  calc w (R : F) * w (z.val (aeval y (a i))) * w (z.val (aeval y (τ i)))
      ≤ 1 * w (z.val (aeval y (τ i))) := mul_le_mul_of_nonneg_right h1 (apply_nonneg w _)
    _ ≤ _ := by rw [one_mul]; exact h2

private theorem finite_place_sup_option_elim {F : Type} [Field F] [NumberField F] (z : pointed_stalk_hom K F) (y : Fin (r + 1) → K)
    (w : FinitePlace F) {ι' : Type} [Finite ι'] (f : MvPolynomial (Fin (r + 1)) k)
    (τ : ι' → MvPolynomial (Fin (r + 1)) k) :
    ⨆ q : Option ι', w (z.val (aeval y (q.elim f τ))) =
      max (w (z.val (aeval y f))) (⨆ i, w (z.val (aeval y (τ i)))) :=
  option_sup_decompose (fun q => w (z.val (aeval y (q.elim f τ)))) fun _ => apply_nonneg w _

private theorem max_product_real_inequality {A B n c : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hn : 0 ≤ n) (h_chart_def : A ≤ c)
    (hBc : B ≤ c) (hnc : n ≤ c) (hAB : A * B ≤ c * n) : max A n * max B n ≤ c * n := by
  rcases le_total A n with h | h <;> rcases le_total B n with h' | h'
  · rw [max_eq_right h, max_eq_right h']
    nlinarith
  · rw [max_eq_right h, max_eq_left h']
    nlinarith
  · rw [max_eq_left h, max_eq_right h']
    nlinarith
  · rw [max_eq_left h, max_eq_left h']
    exact hAB

private theorem derivation_quotient_wronskian_identity_height_function_valuation_bounds (D₁ D₂ : Derivation k K K) {A B : K} (hB : B ≠ 0) :
    D₁ A * D₂ B - D₂ A * D₁ B = B * (D₁ (A / B) * D₂ B - D₂ (A / B) * D₁ B) := by
  rw [Derivation.leibniz_div, Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
  ring

private theorem infinite_place_sub_triangle_infinite_place_poly_bounds {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (x y : F) :
    w (x - y) ≤ max (w x) (w y) := by
  rw [sub_eq_add_neg]
  exact (FinitePlace.add_le w x (-y)).trans (by rw [map_neg_eq_map])

private theorem nonarchimedean_one_plus_s {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {U : F} (hU : w U < 1) :
    w (1 + U) = 1 := by
  apply le_antisymm
  · exact (FinitePlace.add_le w 1 U).trans (by rw [map_one]; exact max_le le_rfl hU.le)
  · have h := FinitePlace.add_le w (1 + U) (-U)
    rw [add_neg_cancel_right, map_one, map_neg_eq_map] at h
    rcases le_max_iff.1 h with h' | h'
    · exact h'
    · exact absurd h' (not_le.2 hU)

private theorem log_bound_max_inequality {ν m a G c : ℝ} (hν : 0 ≤ ν) (ha0 : 0 ≤ a) (hG : 0 ≤ G)
    (ha : a ≤ c * ν) (hm : m ≤ a * (G * c)) (hc : 1 ≤ c) :
    -Real.log ν ≤ -Real.log (max m ν) + Real.log (max 1 G) + 2 * Real.log c := by
  have hc0 : 0 ≤ c := by linarith
  have hC : 1 ≤ c ^ 2 * max 1 G := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc) (le_max_left _ _)
  have h := log_ratio_bound_height_function_valuation_bounds hν (le_max_right m ν) (c := c ^ 2 * max 1 G) ?_ hC
  · rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h
    push_cast at h
    linarith
  · refine max_le ?_ (by nlinarith)
    calc m ≤ a * (G * c) := hm
      _ ≤ (c * ν) * (max 1 G * c) :=
        mul_le_mul ha (mul_le_mul_of_nonneg_right (le_max_right 1 G) hc0) (by positivity) (by positivity)
      _ = c ^ 2 * max 1 G * ν := by ring

private theorem product_formula_simplification {F B : Type} [Field F] [NumberField F] (j : Option B → F)
    (u : Option B → Unit → F) (hj : j none = 1) (hu : ∀ i, u none i = 1) (T : Finset (FinitePlace F))
    (if_then_pick : FinitePlace F → Option B) (generic_point_eq : ∀ w ∉ T, if_then_pick w = none) (no_w_ne_one : ∀ w ∈ T, ∀ i, w (u (if_then_pick w) i) = 1) :
    height_sum_diophantine_approximation_framework_2_2 j u (fun _ => none) if_then_pick = ∑ w ∈ T, Real.log (w (j (if_then_pick w))) := by
  classical
  unfold height_sum_diophantine_approximation_framework_2_2
  have h1 : ∑ v : InfinitePlace F, v.mult * Real.log (v (j none)) = 0 := by simp [hj]
  rw [h1, zero_add, finsum_eq_sum_of_support_subset (s := T)]
  · refine Finset.sum_congr rfl fun w hw => ?_
    have : ¬ ∃ i, w (u (if_then_pick w) i) ≠ 1 := by
      push_neg
      exact no_w_ne_one w hw
    rw [if_neg this, sub_zero]
  · intro w hw
    by_contra h_w_mem_t
    apply hw
    simp [generic_point_eq w h_w_mem_t, hj, hu]

theorem ideal_kernel_surjective_implies_property [NumberField k] (ξ : Fin (r + 1) → K) (b : Fin (r + 1)) {ι' : Type} [Finite ι']
    (τ : ι' → MvPolynomial (Fin (r + 1)) k) (hτ : Ideal.span (Set.range τ) ⊔ RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K) = ⊤) :
    ω.choice_admissibility ξ (def_height_function_height_function_valuation_bounds ξ b τ) := by
  classical
  have := Fintype.ofFinite ι'
  obtain ⟨a, ha⟩ := exists_rep_in_span_ker τ
    (show (1 : MvPolynomial (Fin (r + 1)) k) ∈ Ideal.span (Set.range τ) ⊔ RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K) from hτ ▸ Submodule.mem_top)
  obtain ⟨R, hR, h_transform_set⟩ := exists_uniform_denominator (r := r) (Finset.univ.image a)
  refine gluing_data_structure_derivation_height_main.choice_admissibility.weight_dominate 0 (Finset.univ.image fun l => ξ l / ξ b) fun d =>
    ⟨d * Real.log R, fun F _ _ hd z hz hk t ⟨T, hT, ht⟩ => ?_⟩
  have hy : ∀ l, ξ l / ξ b ∈ z.A := fun l => hz _ (Finset.mem_image_of_mem _ (Finset.mem_univ l))
  have pos_log_bound : ∀ w ∈ T, -Real.log (⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (τ i)))) ≤
      -Real.log (w (R : F)) := by
    intro w hw
    have r_nonneg : 0 < w (R : F) := FinitePlace.pos_iff.2 (by exact_mod_cast hR.ne')
    have h1 := finite_place_val_sum_product_bound hk hy w R a τ
      (fun i m => h_transform_set F (ring_hom_of_val z hk) w (a i) (Finset.mem_image_of_mem _ (Finset.mem_univ i)) m) (hT w hw)
    rw [← eval_sum_mul_eq_sum_eval_mul hk hy, ← ha, map_one, valuation_preserves_one_algebraic_independence_derivations_2, map_one, mul_one] at h1
    linarith [Real.log_le_log r_nonneg h1]
  have hsum := sum_log_bound_height_function_valuation_bounds R hR T
  have hL := gluing_data_structure_derivation_height_main.log_discriminant_bound_good_points_derivations F
  have h_log_pow_eq : 0 ≤ Real.log R := Real.log_nonneg (by exact_mod_cast hR)
  rw [ht]
  calc ∑ w ∈ T, -Real.log (⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (τ i))))
      ≤ ∑ w ∈ T, -Real.log (w (R : F)) := Finset.sum_le_sum pos_log_bound
    _ ≤ finrank ℚ F * Real.log R := hsum
    _ ≤ 0 * ω.restricted_log_height_good_points_derivations (fun l => z.val (ξ l)) + d * Real.log R * (1 + Real.log |(discr F : ℝ)|) := by
      rw [hd, zero_mul, zero_add]
      nlinarith [mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) h_log_pow_eq]

theorem ideal_property_product_closure [NumberField k] (ξ : Fin (r + 1) → K) (b : Fin (r + 1)) {ι' : Type} [Finite ι']
    (τ : ι' → MvPolynomial (Fin (r + 1)) k) (f g : MvPolynomial (Fin (r + 1)) k)
    (hfg : f * g ∈ Ideal.span (Set.range τ) ⊔ RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K))
    (hf : ω.choice_admissibility ξ (def_height_function_height_function_valuation_bounds ξ b fun q : Option ι' => q.elim f τ))
    (hg : ω.choice_admissibility ξ (def_height_function_height_function_valuation_bounds ξ b fun q : Option ι' => q.elim g τ)) :
    ω.choice_admissibility ξ (def_height_function_height_function_valuation_bounds ξ b τ) := by
  classical
  have := Fintype.ofFinite ι'
  obtain ⟨a, ha⟩ := exists_rep_in_span_ker τ hfg
  obtain ⟨R, hR, h_transform_set⟩ := exists_uniform_denominator (r := r) (Finset.univ.image a ∪ Finset.univ.image τ ∪ {f, g})
  refine (hf.add hg).mono (Finset.univ.image fun l => ξ l / ξ b) 0 fun d =>
    ⟨d * Real.log R, fun F _ _ hd z hz hk t ⟨T, hT, ht⟩ => ?_⟩
  have hy : ∀ l, ξ l / ξ b ∈ z.A := fun l => hz _ (Finset.mem_image_of_mem _ (Finset.mem_univ l))
  refine ⟨(∑ w ∈ T, -Real.log (⨆ q : Option ι', w (z.val (aeval (fun l => ξ l / ξ b) (q.elim f τ))))) +
      ∑ w ∈ T, -Real.log (⨆ q : Option ι', w (z.val (aeval (fun l => ξ l / ξ b) (q.elim g τ)))),
    ⟨_, _, ⟨T, hT, rfl⟩, ⟨T, hT, rfl⟩, le_rfl⟩, ?_⟩
  have pos_log_bound : ∀ w ∈ T, -Real.log (⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (τ i)))) ≤
      -Real.log (⨆ q : Option ι', w (z.val (aeval (fun l => ξ l / ξ b) (q.elim f τ)))) +
      -Real.log (⨆ q : Option ι', w (z.val (aeval (fun l => ξ l / ξ b) (q.elim g τ)))) +
      -Real.log (w (R : F)) := by
    intro w hw
    have r_nonneg : 0 < w (R : F) := FinitePlace.pos_iff.2 (by exact_mod_cast hR.ne')
    have hc : 1 ≤ (w (R : F))⁻¹ := (one_le_inv₀ r_nonneg).2 (finite_place_rational_bound w R)
    have hle : ∀ p ∈ Finset.univ.image a ∪ Finset.univ.image τ ∪ {f, g},
        w (z.val (aeval (fun l => ξ l / ξ b) p)) ≤ (w (R : F))⁻¹ := fun p hp => by
      rw [← one_div, le_div_iff₀' r_nonneg]
      exact finite_place_bound_on_aeval hk hy w R p (h_transform_set F (ring_hom_of_val z hk) w p hp) (hT w hw)
    have h_nonneg_6 : 0 ≤ ⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (τ i))) :=
      Real.iSup_nonneg fun i => apply_nonneg w _
    have h_val_nonzero_4 : ⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (τ i))) ≤ (w (R : F))⁻¹ :=
      Real.iSup_le (fun i => hle _ (by simp)) (inv_nonneg.2 r_nonneg.le)
    have hfg' : w (z.val (aeval (fun l => ξ l / ξ b) f)) * w (z.val (aeval (fun l => ξ l / ξ b) g)) ≤
        (w (R : F))⁻¹ * ⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (τ i))) := by
      have h1 := finite_place_val_sum_product_bound hk hy w R a τ
        (fun i m => h_transform_set F (ring_hom_of_val z hk) w (a i) (by simp) m) (hT w hw)
      rw [← eval_sum_mul_eq_sum_eval_mul hk hy, ← ha, map_mul, valuation_preserves_multiplication_algebraic_independence_derivations_2 z (aeval_in_valuation_subring_mv_poly_coefficient_bounds hk hy f) (aeval_in_valuation_subring_mv_poly_coefficient_bounds hk hy g), map_mul] at h1
      rw [inv_mul_eq_div, le_div_iff₀' r_nonneg]
      exact h1
    rw [finite_place_sup_option_elim z _ w f τ, finite_place_sup_option_elim z _ w g τ]
    have := log_product_bound_height_function_valuation_bounds h_nonneg_6 (le_max_right _ _) (le_max_right _ _)
      (max_product_real_inequality (apply_nonneg w _) (apply_nonneg w _) h_nonneg_6 (hle f (by simp)) (hle g (by simp)) h_val_nonzero_4 hfg')
      (max_le (hle f (by simp)) h_val_nonzero_4) (max_le (hle g (by simp)) h_val_nonzero_4) hc
    rwa [Real.log_inv] at this
  have hsum := sum_log_bound_height_function_valuation_bounds R hR T
  have hL := gluing_data_structure_derivation_height_main.log_discriminant_bound_good_points_derivations F
  have h_log_pow_eq : 0 ≤ Real.log R := Real.log_nonneg (by exact_mod_cast hR)
  have h2 := Finset.sum_le_sum pos_log_bound
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h2
  rw [ht, hd] at *
  nlinarith [mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) h_log_pow_eq]

theorem wronskian_nonvanishing_implies_property [NumberField k] (hρ : aeval_scaling_coefficients ρ) {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}
    (Φ : ω.good_basis_structure_derivation_height_main o ξ) {b : Fin (r + 1)} (hb : ω.Λ b = ∅) (tail_in_ball : ξ b ≠ 0)
    {d : Fin Φ.n → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k}
    (hd : ∀ i l, Φ.D i (ξ l / ξ b) = aeval (fun j => ξ j / ξ b) (d i l)) (log_ratio_nonneg : derivation_ratio_height_bound_derivation_height_main) {ι' : Type}
    [Finite ι'] (τ : ι' → MvPolynomial (Fin (r + 1)) k) {s₁ s₂ : MvPolynomial (Fin (r + 1)) k}
    (h₁ : s₁ ∈ Ideal.span (Set.range τ) ⊔ RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K)) (h₂ : s₂ ∈ Ideal.span (Set.range τ) ⊔ RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K)) (i j : Fin Φ.n)
    (hM : (∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂) ∉ Ideal.span (Set.range τ) ⊔ RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K))
    (hs : ω.choice_admissibility ξ (def_height_function_height_function_valuation_bounds ξ b fun q : Option ι' => q.elim ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂)) τ)) :
    ω.choice_admissibility ξ (def_height_function_height_function_valuation_bounds ξ b τ) := by
  classical
  have := Fintype.ofFinite ι'
  have hchain : ∀ (c : Fin Φ.n) (s : MvPolynomial (Fin (r + 1)) k),
      aeval (fun l => ξ l / ξ b) (∑ l, d c l * pderiv l s) = Φ.D c (aeval (fun l => ξ l / ξ b) s) := by
    intro c s
    rw [derivation_extension_and_kernel_structure.module_end_int_poly_commute (Φ.D c) (fun l => ξ l / ξ b) s, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    show _ = _ • Φ.D c (ξ l / ξ b)
    rw [hd c l, map_mul, smul_eq_mul, mul_comm]
  have existence_of_differentiable_determinant_function : RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K) ≤ Ideal.span (Set.range τ) ⊔ RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K) := le_sup_right
  have y_is_n_smul_x : aeval (fun l => ξ l / ξ b) ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂)) = Φ.D i (aeval (fun l => ξ l / ξ b) s₁) * Φ.D j (aeval (fun l => ξ l / ξ b) s₂) -
      Φ.D j (aeval (fun l => ξ l / ξ b) s₁) * Φ.D i (aeval (fun l => ξ l / ξ b) s₂) := by
    simp only [map_sub, map_mul, hchain]
  have h_left_ne_zero : aeval (fun l => ξ l / ξ b) s₁ ≠ 0 := fun h0 => hM (existence_of_differentiable_determinant_function (by rw [RingHom.mem_ker, y_is_n_smul_x, h0]; simp))
  have right_ne_zero : aeval (fun l => ξ l / ξ b) s₂ ≠ 0 := fun h0 => hM (existence_of_differentiable_determinant_function (by rw [RingHom.mem_ker, y_is_n_smul_x, h0]; simp))
  obtain ⟨fn, bilinear_form_neg_left⟩ : ∃ fn : Fin 2 × Fin 2 × Fin 2 → K, ∀ e p c, fn (e, p, c) = (if p = 0 then 0 else 1) +
      (if e = 0 then aeval (fun l => ξ l / ξ b) s₁ / aeval (fun l => ξ l / ξ b) s₂ else aeval (fun l => ξ l / ξ b) s₂ / aeval (fun l => ξ l / ξ b) s₁) :=
    ⟨fun β => (if β.2.1 = 0 then 0 else 1) +
      (if β.1 = 0 then aeval (fun l => ξ l / ξ b) s₁ / aeval (fun l => ξ l / ξ b) s₂ else aeval (fun l => ξ l / ξ b) s₂ / aeval (fun l => ξ l / ξ b) s₁), fun _ _ _ => rfl⟩
  obtain ⟨idx, hidx⟩ : ∃ idx : Fin 2 × Fin 2 × Fin 2 → Fin Φ.n, ∀ e p c, idx (e, p, c) = if c = 0 then i else j :=
    ⟨fun β => if β.2.2 = 0 then i else j, fun _ _ _ => rfl⟩
  have h_main_result_10 := log_ratio_nonneg k r ι ρ hρ ω K o ξ Φ {β : Fin 2 × Fin 2 × Fin 2 // Φ.D (idx β) (fn β) ≠ 0} (fun β => fn β.1) (fun β => idx β.1) (fun β => β.2)
  obtain ⟨a₁, ha₁⟩ := exists_rep_in_span_ker τ h₁
  obtain ⟨a₂, ha₂⟩ := exists_rep_in_span_ker τ h₂
  obtain ⟨R, hR, h_transform_set⟩ := exists_uniform_denominator (r := r) (Finset.univ.image a₁ ∪ Finset.univ.image a₂ ∪
    Finset.univ.image τ ∪ {∑ l, d i l * pderiv l s₁, ∑ l, d j l * pderiv l s₁, ∑ l, d i l * pderiv l s₂,
      ∑ l, d j l * pderiv l s₂})
  refine (hs.add h_main_result_10).mono (Finset.univ.image (fun l => ξ l / ξ b) ∪ (Finset.univ.image fn ∪
    (Finset.univ.image (fun β => Φ.D (idx β) (fn β)) ∪ Finset.univ.image (fun β => Φ.D (idx β) (fn β) / fn β)))) 0
    fun generator_difference_2 => ⟨2 * generator_difference_2 * Real.log R, fun F _ _ iterated_deriv_eq z hz hk t ⟨T, hT, ht⟩ => ?_⟩
  have hy : ∀ l, ξ l / ξ b ∈ z.A := fun l => hz _ (by simp)
  have h_fn_in_a : ∀ β, fn β ∈ z.A := fun β => hz _ (by simp)
  have hDA : ∀ β, Φ.D (idx β) (fn β) ∈ z.A := fun β => hz _ (by simp)
  have h_div_in_za : ∀ β, Φ.D (idx β) (fn β) / fn β ∈ z.A := fun β => hz _ (by simp)
  obtain ⟨pair_element, j_eq_j_prime⟩ : ∃ pair_element : Option {β : Fin 2 × Fin 2 × Fin 2 // Φ.D (idx β) (fn β) ≠ 0} → F,
      pair_element = fun β => β.elim 1 fun β => z.val (Φ.D (idx β.1) (fn β.1) / fn β.1) := ⟨_, rfl⟩
  obtain ⟨psi_alpha, h_u_le_pow13⟩ : ∃ psi_alpha : Option {β : Fin 2 × Fin 2 × Fin 2 // Φ.D (idx β) (fn β) ≠ 0} → Unit → F,
      psi_alpha = fun β _ => β.elim 1 fun β => z.val (fn β.1) := ⟨_, rfl⟩
  have pos_log_bound : ∀ w ∈ T, ∃ β : Option {β : Fin 2 × Fin 2 × Fin 2 // Φ.D (idx β) (fn β) ≠ 0}, (∀ i', w (psi_alpha β i') = 1) ∧
      -Real.log (⨆ q, w (z.val (aeval (fun l => ξ l / ξ b) (τ q)))) ≤
        -Real.log (⨆ q : Option ι', w (z.val (aeval (fun l => ξ l / ξ b) (q.elim ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂)) τ)))) + Real.log (w (pair_element β)) +
          2 * -Real.log (w (R : F)) := by
    intro w hw
    have r_nonneg : 0 < w (R : F) := FinitePlace.pos_iff.2 (by exact_mod_cast hR.ne')
    have hc : 1 ≤ (w (R : F))⁻¹ := (one_le_inv₀ r_nonneg).2 (finite_place_rational_bound w R)
    have h_log_pow_eq : 0 ≤ -Real.log (w (R : F)) := by
      linarith [Real.log_nonpos r_nonneg.le (finite_place_rational_bound w R)]
    have hle : ∀ p ∈ Finset.univ.image a₁ ∪ Finset.univ.image a₂ ∪ Finset.univ.image τ ∪
        {∑ l, d i l * pderiv l s₁, ∑ l, d j l * pderiv l s₁, ∑ l, d i l * pderiv l s₂, ∑ l, d j l * pderiv l s₂},
        w (z.val (aeval (fun l => ξ l / ξ b) p)) ≤ (w (R : F))⁻¹ := fun p hp => by
      rw [← one_div, le_div_iff₀' r_nonneg]
      exact finite_place_bound_on_aeval hk hy w R p (h_transform_set F (ring_hom_of_val z hk) w p hp) (hT w hw)
    have h_nonneg_6 : 0 ≤ ⨆ q, w (z.val (aeval (fun l => ξ l / ξ b) (τ q))) := Real.iSup_nonneg fun q => apply_nonneg w _
    have h_sum_bound_4 : ∀ (s : MvPolynomial (Fin (r + 1)) k) (a : ι' → MvPolynomial (Fin (r + 1)) k),
        aeval (fun l => ξ l / ξ b) s = aeval (fun l => ξ l / ξ b) (∑ q, a q * τ q) →
        (∀ q m, w ((R : F) * ring_hom_of_val z hk ((a q).coeff m)) ≤ 1) →
        w (z.val (aeval (fun l => ξ l / ξ b) s)) ≤ (w (R : F))⁻¹ * ⨆ q, w (z.val (aeval (fun l => ξ l / ξ b) (τ q))) := by
      intro s a map_4 ham
      have h1 := finite_place_val_sum_product_bound hk hy w R a τ ham (hT w hw)
      rw [← eval_sum_mul_eq_sum_eval_mul hk hy, ← map_4] at h1
      rw [inv_mul_eq_div, le_div_iff₀' r_nonneg]
      exact h1
    have hs₁ := h_sum_bound_4 s₁ a₁ ha₁ fun q m => h_transform_set F (ring_hom_of_val z hk) w (a₁ q) (by simp) m
    have hs₂ := h_sum_bound_4 s₂ a₂ ha₂ fun q m => h_transform_set F (ring_hom_of_val z hk) w (a₂ q) (by simp) m
    rw [finite_place_sup_option_elim z _ w _ τ]
    generalize (⨆ q, w (z.val (aeval (fun l => ξ l / ξ b) (τ q)))) = ν at h_nonneg_6 hs₁ hs₂ ⊢
    have scaled_sum_bound : ∀ (e : Fin 2) (scaled_partial_sum_probabilistic_independence_bounds_2 h_remaining_11 : MvPolynomial (Fin (r + 1)) k) (c₁ c₂ : Fin Φ.n),
        (if e = 0 then aeval (fun l => ξ l / ξ b) s₁ / aeval (fun l => ξ l / ξ b) s₂ else aeval (fun l => ξ l / ξ b) s₂ / aeval (fun l => ξ l / ξ b) s₁) =
          aeval (fun l => ξ l / ξ b) scaled_partial_sum_probabilistic_independence_bounds_2 / aeval (fun l => ξ l / ξ b) h_remaining_11 →
        aeval (fun l => ξ l / ξ b) h_remaining_11 ≠ 0 → (c₁ = i ∧ c₂ = j ∨ c₁ = j ∧ c₂ = i) →
        aeval (fun l => ξ l / ξ b) ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂)) = aeval (fun l => ξ l / ξ b) h_remaining_11 * (Φ.D c₁ (aeval (fun l => ξ l / ξ b) scaled_partial_sum_probabilistic_independence_bounds_2 / aeval (fun l => ξ l / ξ b) h_remaining_11) * Φ.D c₂ (aeval (fun l => ξ l / ξ b) h_remaining_11) -
          Φ.D c₂ (aeval (fun l => ξ l / ξ b) scaled_partial_sum_probabilistic_independence_bounds_2 / aeval (fun l => ξ l / ξ b) h_remaining_11) * Φ.D c₁ (aeval (fun l => ξ l / ξ b) h_remaining_11)) →
        w (z.val (aeval (fun l => ξ l / ξ b) scaled_partial_sum_probabilistic_independence_bounds_2)) ≤ w (z.val (aeval (fun l => ξ l / ξ b) h_remaining_11)) →
        w (z.val (aeval (fun l => ξ l / ξ b) h_remaining_11)) ≤ (w (R : F))⁻¹ * ν →
        w (z.val (aeval (fun l => ξ l / ξ b) (∑ l, d c₁ l * pderiv l h_remaining_11))) ≤ (w (R : F))⁻¹ →
        w (z.val (aeval (fun l => ξ l / ξ b) (∑ l, d c₂ l * pderiv l h_remaining_11))) ≤ (w (R : F))⁻¹ →
        ∃ β : Option {β : Fin 2 × Fin 2 × Fin 2 // Φ.D (idx β) (fn β) ≠ 0}, (∀ i', w (psi_alpha β i') = 1) ∧
          -Real.log ν ≤ -Real.log (max (w (z.val (aeval (fun l => ξ l / ξ b) ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂))))) ν) + Real.log (w (pair_element β)) +
            2 * -Real.log (w (R : F)) := by
      intro e scaled_partial_sum_probabilistic_independence_bounds_2 h_remaining_11 c₁ c₂ hbase hD h_cost_bound h_card_bound_6 neg_low_s h_neg_low he₁ he₂
      have h_algebra_map_mem : aeval (fun l => ξ l / ξ b) scaled_partial_sum_probabilistic_independence_bounds_2 / aeval (fun l => ξ l / ξ b) h_remaining_11 ∈ z.A := by
        have := h_fn_in_a (e, 0, 0)
        rwa [bilinear_form_neg_left, if_pos rfl, zero_add, hbase] at this
      have phi_deriv_in_z : ∀ c : Fin 2, Φ.D (if c = 0 then i else j) (aeval (fun l => ξ l / ξ b) scaled_partial_sum_probabilistic_independence_bounds_2 / aeval (fun l => ξ l / ξ b) h_remaining_11) ∈ z.A := fun c => by
        have := hDA (e, 0, c)
        rwa [bilinear_form_neg_left, hidx, if_pos rfl, zero_add, hbase] at this
      have h_d_in_za : ∀ c, (c = i ∨ c = j) → Φ.D c (aeval (fun l => ξ l / ξ b) scaled_partial_sum_probabilistic_independence_bounds_2 / aeval (fun l => ξ l / ξ b) h_remaining_11) ∈ z.A := by
        rintro c (rfl | rfl)
        · simpa using phi_deriv_in_z 0
        · simpa using phi_deriv_in_z 1
      have hc₁ : c₁ = i ∨ c₁ = j := by rcases h_cost_bound with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
      have hc₂ : c₂ = i ∨ c₂ = j := by rcases h_cost_bound with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [h]
      have house_bound_z : z.val (aeval (fun l => ξ l / ξ b) ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂))) = z.val (aeval (fun l => ξ l / ξ b) h_remaining_11) *
          (z.val (Φ.D c₁ (aeval (fun l => ξ l / ξ b) scaled_partial_sum_probabilistic_independence_bounds_2 / aeval (fun l => ξ l / ξ b) h_remaining_11)) * z.val (aeval (fun l => ξ l / ξ b) (∑ l, d c₂ l * pderiv l h_remaining_11)) -
            z.val (Φ.D c₂ (aeval (fun l => ξ l / ξ b) scaled_partial_sum_probabilistic_independence_bounds_2 / aeval (fun l => ξ l / ξ b) h_remaining_11)) * z.val (aeval (fun l => ξ l / ξ b) (∑ l, d c₁ l * pderiv l h_remaining_11))) := by
        rw [h_card_bound_6, ← hchain c₂ h_remaining_11, ← hchain c₁ h_remaining_11,
          valuation_preserves_multiplication_algebraic_independence_derivations_2 z (aeval_in_valuation_subring_mv_poly_coefficient_bounds hk hy _) (z.A.sub_mem (z.A.mul_mem (h_d_in_za c₁ hc₁) (aeval_in_valuation_subring_mv_poly_coefficient_bounds hk hy _))
            (z.A.mul_mem (h_d_in_za c₂ hc₂) (aeval_in_valuation_subring_mv_poly_coefficient_bounds hk hy _))),
          poly_val_sub z (z.A.mul_mem (h_d_in_za c₁ hc₁) (aeval_in_valuation_subring_mv_poly_coefficient_bounds hk hy _)) (z.A.mul_mem (h_d_in_za c₂ hc₂) (aeval_in_valuation_subring_mv_poly_coefficient_bounds hk hy _)),
          valuation_preserves_multiplication_algebraic_independence_derivations_2 z (h_d_in_za c₁ hc₁) (aeval_in_valuation_subring_mv_poly_coefficient_bounds hk hy _), valuation_preserves_multiplication_algebraic_independence_derivations_2 z (h_d_in_za c₂ hc₂) (aeval_in_valuation_subring_mv_poly_coefficient_bounds hk hy _)]
      have h_min_spec : 0 ≤ max (w (z.val (Φ.D i (aeval (fun l => ξ l / ξ b) scaled_partial_sum_probabilistic_independence_bounds_2 / aeval (fun l => ξ l / ξ b) h_remaining_11))))
          (w (z.val (Φ.D j (aeval (fun l => ξ l / ξ b) scaled_partial_sum_probabilistic_independence_bounds_2 / aeval (fun l => ξ l / ξ b) h_remaining_11)))) := le_max_of_le_left (apply_nonneg w _)
      have remainder_bound : w (z.val (aeval (fun l => ξ l / ξ b) ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂)))) ≤ w (z.val (aeval (fun l => ξ l / ξ b) h_remaining_11)) *
          (max (w (z.val (Φ.D i (aeval (fun l => ξ l / ξ b) scaled_partial_sum_probabilistic_independence_bounds_2 / aeval (fun l => ξ l / ξ b) h_remaining_11))))
            (w (z.val (Φ.D j (aeval (fun l => ξ l / ξ b) scaled_partial_sum_probabilistic_independence_bounds_2 / aeval (fun l => ξ l / ξ b) h_remaining_11)))) * (w (R : F))⁻¹) := by
        have key : w (z.val (aeval (fun l => ξ l / ξ b) ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂)))) ≤ w (z.val (aeval (fun l => ξ l / ξ b) h_remaining_11)) *
            (max (w (z.val (Φ.D c₁ (aeval (fun l => ξ l / ξ b) scaled_partial_sum_probabilistic_independence_bounds_2 / aeval (fun l => ξ l / ξ b) h_remaining_11))))
              (w (z.val (Φ.D c₂ (aeval (fun l => ξ l / ξ b) scaled_partial_sum_probabilistic_independence_bounds_2 / aeval (fun l => ξ l / ξ b) h_remaining_11)))) * (w (R : F))⁻¹) := by
          rw [house_bound_z, map_mul]
          refine mul_le_mul_of_nonneg_left ((infinite_place_sub_triangle_infinite_place_poly_bounds w _ _).trans (max_le ?_ ?_)) (apply_nonneg w _)
          · rw [map_mul]
            exact mul_le_mul (le_max_left _ _) he₂ (apply_nonneg w _) (le_max_of_le_left (apply_nonneg w _))
          · rw [map_mul]
            exact mul_le_mul (le_max_right _ _) he₁ (apply_nonneg w _) (le_max_of_le_left (apply_nonneg w _))
        rcases h_cost_bound with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact key
        · rwa [max_comm] at key
      by_cases hD0 : w (z.val (aeval (fun l => ξ l / ξ b) h_remaining_11)) = 0
      · refine ⟨none, fun _ => by simp [h_u_le_pow13], ?_⟩
        have hm0 : w (z.val (aeval (fun l => ξ l / ξ b) ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂)))) = 0 :=
          le_antisymm (by simpa [hD0] using remainder_bound) (apply_nonneg w _)
        rw [hm0, max_eq_right h_nonneg_6, j_eq_j_prime]
        simp only [Option.elim_none, map_one, Real.log_one]
        linarith
      have discriminant_pos : 0 < w (z.val (aeval (fun l => ξ l / ξ b) h_remaining_11)) := lt_of_le_of_ne (apply_nonneg w _) (Ne.symm hD0)
      have hUle : w (z.val (aeval (fun l => ξ l / ξ b) scaled_partial_sum_probabilistic_independence_bounds_2 / aeval (fun l => ξ l / ξ b) h_remaining_11)) ≤ 1 := by
        have hmul : z.val (aeval (fun l => ξ l / ξ b) scaled_partial_sum_probabilistic_independence_bounds_2 / aeval (fun l => ξ l / ξ b) h_remaining_11) * z.val (aeval (fun l => ξ l / ξ b) h_remaining_11) = z.val (aeval (fun l => ξ l / ξ b) scaled_partial_sum_probabilistic_independence_bounds_2) := by
          rw [← valuation_preserves_multiplication_algebraic_independence_derivations_2 z h_algebra_map_mem (aeval_in_valuation_subring_mv_poly_coefficient_bounds hk hy _), div_mul_cancel₀ _ hD]
        have h2 := congrArg w hmul
        rw [map_mul] at h2
        nlinarith
      obtain ⟨β, no_w_ne_one, nonvanishing_log_representation⟩ : ∃ β : Option {β : Fin 2 × Fin 2 × Fin 2 // Φ.D (idx β) (fn β) ≠ 0}, (∀ i', w (psi_alpha β i') = 1) ∧
          Real.log (w (pair_element β)) = Real.log (max 1 (max (w (z.val (Φ.D i (aeval (fun l => ξ l / ξ b) scaled_partial_sum_probabilistic_independence_bounds_2 / aeval (fun l => ξ l / ξ b) h_remaining_11))))
            (w (z.val (Φ.D j (aeval (fun l => ξ l / ξ b) scaled_partial_sum_probabilistic_independence_bounds_2 / aeval (fun l => ξ l / ξ b) h_remaining_11)))))) := by
        by_cases hG : max (w (z.val (Φ.D i (aeval (fun l => ξ l / ξ b) scaled_partial_sum_probabilistic_independence_bounds_2 / aeval (fun l => ξ l / ξ b) h_remaining_11))))
            (w (z.val (Φ.D j (aeval (fun l => ξ l / ξ b) scaled_partial_sum_probabilistic_independence_bounds_2 / aeval (fun l => ξ l / ξ b) h_remaining_11)))) ≤ 1
        · refine ⟨none, fun _ => by simp [h_u_le_pow13], ?_⟩
          rw [j_eq_j_prime, max_eq_left hG]
          simp
        push_neg at hG
        obtain ⟨cs, hcs⟩ : ∃ cs : Fin 2, w (z.val (Φ.D (if cs = 0 then i else j) (aeval (fun l => ξ l / ξ b) scaled_partial_sum_probabilistic_independence_bounds_2 / aeval (fun l => ξ l / ξ b) h_remaining_11))) =
            max (w (z.val (Φ.D i (aeval (fun l => ξ l / ξ b) scaled_partial_sum_probabilistic_independence_bounds_2 / aeval (fun l => ξ l / ξ b) h_remaining_11)))) (w (z.val (Φ.D j (aeval (fun l => ξ l / ξ b) scaled_partial_sum_probabilistic_independence_bounds_2 / aeval (fun l => ξ l / ξ b) h_remaining_11)))) := by
          rcases le_total (w (z.val (Φ.D i (aeval (fun l => ξ l / ξ b) scaled_partial_sum_probabilistic_independence_bounds_2 / aeval (fun l => ξ l / ξ b) h_remaining_11))))
            (w (z.val (Φ.D j (aeval (fun l => ξ l / ξ b) scaled_partial_sum_probabilistic_independence_bounds_2 / aeval (fun l => ξ l / ξ b) h_remaining_11)))) with h | h
          · exact ⟨1, by simp [max_eq_right h]⟩
          · exact ⟨0, by simp [max_eq_left h]⟩
        obtain ⟨substitution_hom, hps⟩ : ∃ substitution_hom : Fin 2, substitution_hom = if w (z.val (aeval (fun l => ξ l / ξ b) scaled_partial_sum_probabilistic_independence_bounds_2 / aeval (fun l => ξ l / ξ b) h_remaining_11)) = 1 then 0 else 1 :=
          ⟨_, rfl⟩
        have h_fn_eq : fn (e, substitution_hom, cs) = (if substitution_hom = 0 then 0 else 1) + aeval (fun l => ξ l / ξ b) scaled_partial_sum_probabilistic_independence_bounds_2 / aeval (fun l => ξ l / ξ b) h_remaining_11 := by
          rw [bilinear_form_neg_left, hbase]
        have phi_d_eq : Φ.D (idx (e, substitution_hom, cs)) (fn (e, substitution_hom, cs)) =
            Φ.D (if cs = 0 then i else j) (aeval (fun l => ξ l / ξ b) scaled_partial_sum_probabilistic_independence_bounds_2 / aeval (fun l => ξ l / ξ b) h_remaining_11) := by
          rw [h_fn_eq, hidx, map_add]
          split_ifs <;> simp
        have h_d_nonempty : Φ.D (idx (e, substitution_hom, cs)) (fn (e, substitution_hom, cs)) ≠ 0 := by
          intro h0
          rw [phi_d_eq] at h0
          rw [h0, valuation_zero_maps_zero, map_zero] at hcs
          linarith
        have hw1 : w (z.val (fn (e, substitution_hom, cs))) = 1 := by
          rw [h_fn_eq]
          by_cases extension_defect : w (z.val (aeval (fun l => ξ l / ξ b) scaled_partial_sum_probabilistic_independence_bounds_2 / aeval (fun l => ξ l / ξ b) h_remaining_11)) = 1
          · rw [hps, if_pos extension_defect, if_pos rfl, zero_add]
            exact extension_defect
          · rw [hps, if_neg extension_defect, if_neg (by decide), val_additive_on_A_height_and_valuation_bounds z z.A.one_mem h_algebra_map_mem, valuation_preserves_one_algebraic_independence_derivations_2]
            exact nonarchimedean_one_plus_s w (lt_of_le_of_ne hUle extension_defect)
        refine ⟨some ⟨(e, substitution_hom, cs), h_d_nonempty⟩, fun _ => by simpa [h_u_le_pow13] using hw1, ?_⟩
        have h_fn_ne_zero : fn (e, substitution_hom, cs) ≠ 0 := fun h => h_d_nonempty (by rw [h, map_zero])
        have h_val_div_mul : z.val (Φ.D (idx (e, substitution_hom, cs)) (fn (e, substitution_hom, cs)) / fn (e, substitution_hom, cs)) * z.val (fn (e, substitution_hom, cs)) =
            z.val (Φ.D (idx (e, substitution_hom, cs)) (fn (e, substitution_hom, cs))) := by
          rw [← valuation_preserves_multiplication_algebraic_independence_derivations_2 z (h_div_in_za _) (h_fn_in_a _), div_mul_cancel₀ _ h_fn_ne_zero]
        have h2 := congrArg w h_val_div_mul
        rw [map_mul, hw1, mul_one] at h2
        rw [j_eq_j_prime, max_eq_right hG.le]
        simp only [Option.elim_some]
        rw [h2, phi_d_eq, hcs]
      have h := log_bound_max_inequality h_nonneg_6 (apply_nonneg w _) h_min_spec h_neg_low remainder_bound hc
      rw [Real.log_inv, ← nonvanishing_log_representation] at h
      exact ⟨β, no_w_ne_one, h⟩
    rcases le_total (w (z.val (aeval (fun l => ξ l / ξ b) s₁))) (w (z.val (aeval (fun l => ξ l / ξ b) s₂))) with neg_low_s | neg_low_s
    · exact scaled_sum_bound 0 s₁ s₂ i j (by simp) right_ne_zero (Or.inl ⟨rfl, rfl⟩)
        (y_is_n_smul_x.trans (derivation_quotient_wronskian_identity_height_function_valuation_bounds (Φ.D i) (Φ.D j) right_ne_zero)) neg_low_s hs₂ (hle _ (by simp)) (hle _ (by simp))
    · refine scaled_sum_bound 1 s₂ s₁ j i (by simp) h_left_ne_zero (Or.inr ⟨rfl, rfl⟩) ?_ neg_low_s hs₁ (hle _ (by simp)) (hle _ (by simp))
      rw [y_is_n_smul_x, ← derivation_quotient_wronskian_identity_height_function_valuation_bounds (Φ.D j) (Φ.D i) h_left_ne_zero]
      ring
  choose if_then_pick generic_point_eq using pos_log_bound
  obtain ⟨h_equiv_data, h_span_reduction⟩ : ∃ h_equiv_data : FinitePlace F → Option {β : Fin 2 × Fin 2 × Fin 2 // Φ.D (idx β) (fn β) ≠ 0}, h_equiv_data = fun w => if h : w ∈ T then if_then_pick w h else none :=
    ⟨_, rfl⟩
  have hsum := product_formula_simplification pair_element psi_alpha (by rw [j_eq_j_prime]; rfl) (fun _ => by rw [h_u_le_pow13]; rfl) T h_equiv_data
    (fun w hw => by simp only [h_span_reduction, dif_neg hw]) (fun w hw i' => by simp only [h_span_reduction, dif_pos hw]; exact (generic_point_eq w hw).1 i')
  refine ⟨(∑ w ∈ T, -Real.log (⨆ q : Option ι', w (z.val (aeval (fun l => ξ l / ξ b) (q.elim ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂)) τ))))) +
      height_sum_diophantine_approximation_framework_2_2 pair_element psi_alpha (fun _ => none) h_equiv_data,
    ⟨_, _, ⟨T, hT, rfl⟩, ⟨fun _ => none, h_equiv_data, by rw [j_eq_j_prime, h_u_le_pow13]⟩, le_rfl⟩, ?_⟩
  have hR' := sum_log_bound_height_function_valuation_bounds R hR T
  have hL := gluing_data_structure_derivation_height_main.log_discriminant_bound_good_points_derivations F
  have h_log_pow_eq : 0 ≤ Real.log R := Real.log_nonneg (by exact_mod_cast hR)
  have h2 : t ≤ (∑ w ∈ T, -Real.log (⨆ q : Option ι', w (z.val (aeval (fun l => ξ l / ξ b) (q.elim ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂)) τ))))) +
      (∑ w ∈ T, Real.log (w (pair_element (h_equiv_data w)))) + 2 * ∑ w ∈ T, -Real.log (w (R : F)) := by
    rw [ht]
    calc ∑ w ∈ T, -Real.log (⨆ q, w (z.val (aeval (fun l => ξ l / ξ b) (τ q))))
        ≤ ∑ w ∈ T, (-Real.log (⨆ q : Option ι', w (z.val (aeval (fun l => ξ l / ξ b) (q.elim ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂)) τ)))) +
            Real.log (w (pair_element (h_equiv_data w))) + 2 * -Real.log (w (R : F))) := by
          refine Finset.sum_le_sum fun w hw => ?_
          have := (generic_point_eq w hw).2
          simp only [h_span_reduction, dif_pos hw]
          exact this
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum]
  rw [iterated_deriv_eq] at hR'
  nlinarith [mul_nonneg (Nat.cast_nonneg generator_difference_2 : (0 : ℝ) ≤ generator_difference_2) h_log_pow_eq]

theorem transcendence_degree_bound_implies_property [NumberField k] (hρ : aeval_scaling_coefficients ρ) {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}
    (Φ : ω.good_basis_structure_derivation_height_main o ξ) {b : Fin (r + 1)} (hb : ω.Λ b = ∅) (tail_in_ball : ξ b ≠ 0)
    {d : Fin Φ.n → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k}
    (hd : ∀ i l, Φ.D i (ξ l / ξ b) = aeval (fun j => ξ j / ξ b) (d i l)) (log_ratio_nonneg : derivation_ratio_height_bound_derivation_height_main)
    (J : Ideal (MvPolynomial (Fin (r + 1)) k)) :
    ∀ (ι' : Type) [Finite ι'] (τ : ι' → MvPolynomial (Fin (r + 1)) k),
      Ideal.span (Set.range τ) ⊔ RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K) = J →
      (∀ (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L), def_specialization k (fun l => ξ l / ξ b) x →
        (∀ i, aeval x (τ i) = 0) → Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) + 2 ≤ Φ.n) →
      ω.choice_admissibility ξ (def_height_function_height_function_valuation_bounds ξ b τ) := by
  induction J using WellFoundedGT.induction with
  | _ J ih =>
  intro ι' _ τ left_kernel_of_one_minus_eps hH
  have group_morphism_eq_of_hom_eq : ∀ f : MvPolynomial (Fin (r + 1)) k,
      Ideal.span (Set.range fun q : Option ι' => q.elim f τ) ⊔ RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K) = J ⊔ Ideal.span {f} := fun f => by
    have hr : Set.range (fun q : Option ι' => q.elim f τ) = insert f (Set.range τ) := by
      ext p
      constructor
      · rintro ⟨q, rfl⟩
        cases q with
        | none => exact Set.mem_insert _ _
        | some i => exact Set.mem_insert_of_mem _ ⟨i, rfl⟩
      · rintro (rfl | ⟨i, rfl⟩)
        exacts [⟨none, rfl⟩, ⟨some i, rfl⟩]
    rw [hr, Ideal.span_insert, ← left_kernel_of_one_minus_eps, sup_assoc]
    exact sup_comm _ _
  have h_apply_4 : ∀ f : MvPolynomial (Fin (r + 1)) k, ∀ (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L),
      def_specialization k (fun l => ξ l / ξ b) x → (∀ q : Option ι', aeval x (q.elim f τ) = 0) →
      Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) + 2 ≤ Φ.n :=
    fun f L _ _ x hx h0 => hH L x hx fun i => h0 (some i)
  have hlt : ∀ f, f ∉ J → J < J ⊔ Ideal.span {f} := fun f hf =>
    lt_of_le_of_ne le_sup_left fun h => hf (h ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self f))
  by_cases htop : J = ⊤
  · exact ideal_kernel_surjective_implies_property ξ b τ (left_kernel_of_one_minus_eps.trans htop)
  by_cases hprime : J.IsPrime
  · have existence_of_differentiable_determinant_function : RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K) ≤ J := left_kernel_of_one_minus_eps ▸ le_sup_right
    have pred_trace := hH (fraction_ring_of_quotient J) (variables_in_fraction_ring J)
      (fun q hq => (aeval_vanishes_iff_in_ideal J q).2 (existence_of_differentiable_determinant_function (RingHom.mem_ker.2 hq)))
      fun i => (aeval_vanishes_iff_in_ideal J _).2 (left_kernel_of_one_minus_eps ▸ Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩))
    obtain ⟨s₁, h₁, s₂, h₂, i, j, hM⟩ := jacobian_nonvanishing_over_prime_ideal hρ Φ hb tail_in_ball hd J existence_of_differentiable_determinant_function pred_trace
    exact wronskian_nonvanishing_implies_property hρ Φ hb tail_in_ball hd log_ratio_nonneg τ (left_kernel_of_one_minus_eps ▸ h₁) (left_kernel_of_one_minus_eps ▸ h₂) i j (left_kernel_of_one_minus_eps ▸ hM)
      (ih _ (hlt _ hM) (Option ι') _ (group_morphism_eq_of_hom_eq _) (h_apply_4 _))
  · obtain ⟨f, g, hfg, hf, hg⟩ : ∃ f g, f * g ∈ J ∧ f ∉ J ∧ g ∉ J := by
      by_contra hcon
      push_neg at hcon
      exact hprime ⟨htop, fun {f g} h => or_iff_not_imp_left.2 (hcon f g h)⟩
    exact ideal_property_product_closure ξ b τ f g (left_kernel_of_one_minus_eps ▸ hfg) (ih _ (hlt f hf) (Option ι') _ (group_morphism_eq_of_hom_eq f) (h_apply_4 f))
      (ih _ (hlt g hg) (Option ι') _ (group_morphism_eq_of_hom_eq g) (h_apply_4 g))

end height_function_valuation_bounds

theorem main_implication_chain_four_holds : height_function_valuation_bounds := by
  intro log_ratio_nonneg k _ _ r ι ρ hρ ω K _ _ o ξ Φ _ b hb tail_in_ball ι' _ τ hτ
  obtain ⟨d, hd⟩ := transcendence_degree_linear_independence.derivation_sum_decomposition Φ hb
  exact height_function_valuation_bounds.transcendence_degree_bound_implies_property hρ Φ hb tail_in_ball hd log_ratio_nonneg _ ι' τ rfl fun L _ _ x hx h0 => hτ L x hx h0

end valuation_height_bounds_4.derivation_height_main
