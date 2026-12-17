module
public import Proofs.valuation_heights_kahler

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial IntermediateField bounded_height_framework.V diophantine_approximation_height_bounds Finset

namespace finite_place_valuation_bounds

section Values
variable {K F : Type} [Field K] [Field F]

theorem valuation_maps_one_to_one_valuation_ring_hom_and_derivations (z : valuation_data_diophantine_approximation_framework_2 K F) : z.val 1 = 1 := by
  simp only [valuation_data_diophantine_approximation_framework_2.val, z.A.one_mem, dite_true]
  exact map_one z.φ

theorem valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations (z : valuation_data_diophantine_approximation_framework_2 K F) : z.val 0 = 0 := by
  simp only [valuation_data_diophantine_approximation_framework_2.val, z.A.zero_mem, dite_true]
  exact map_zero z.φ

theorem valuation_preserves_multiplication_valuation_ring_hom_and_derivations (z : valuation_data_diophantine_approximation_framework_2 K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  simp only [valuation_data_diophantine_approximation_framework_2.val, hx, hy, z.A.mul_mem hx hy, dite_true]
  exact map_mul z.φ ⟨x, hx⟩ ⟨y, hy⟩

theorem rel_inv_eq_inv_val (z : valuation_data_diophantine_approximation_framework_2 K F) {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) (h0 : x ≠ 0) :
    z.val x⁻¹ = (z.val x)⁻¹ ∧ z.val x ≠ 0 := by
  have h : z.val x * z.val x⁻¹ = 1 := by rw [← valuation_preserves_multiplication_valuation_ring_hom_and_derivations z hx hx', mul_inv_cancel₀ h0, valuation_maps_one_to_one_valuation_ring_hom_and_derivations]
  exact ⟨eq_inv_of_mul_eq_one_right h, left_ne_zero_of_mul_eq_one h⟩

theorem valuation_map_div (z : valuation_data_diophantine_approximation_framework_2 K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) (hy' : y⁻¹ ∈ z.A) (h0 : y ≠ 0) :
    z.val (x / y) = z.val x / z.val y := by
  rw [div_eq_mul_inv, valuation_preserves_multiplication_valuation_ring_hom_and_derivations z hx hy', (rel_inv_eq_inv_val z hy hy' h0).1, div_eq_mul_inv]

end Values

section ramification_filtration
variable {F : Type} [Field F] [NumberField F]

def finite_place_valuation_subring_finite_place_valuation_bounds_3 (w : FinitePlace F) : ValuationSubring F where
  carrier := {x | w x ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_mul] at *
    calc w a * w b ≤ 1 * 1 := mul_le_mul ha hb (by positivity) zero_le_one
      _ = 1 := one_mul 1
  one_mem' := by simp
  add_mem' {a b} ha hb := (FinitePlace.add_le w a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha
  mem_or_inv_mem' x := by
    rcases le_or_gt (w x) 1 with h | h
    · exact Or.inl h
    · right
      show w x⁻¹ ≤ 1
      rw [map_inv₀]
      exact inv_le_one_of_one_le₀ h.le

theorem mem_finite_place_valuation_subring_iff {w : FinitePlace F} {x : F} : x ∈ finite_place_valuation_subring_finite_place_valuation_bounds_3 w ↔ w x ≤ 1 := Iff.rfl

theorem finite_place_value_gt_one_implies_ge_two {w : FinitePlace F} {x : F} (h : 1 < w x) : 2 ≤ w x := by
  rw [← FinitePlace.norm_embedding_eq] at h ⊢
  exact FinitePlace.two_le_norm_of_one_lt_norm F _ h

theorem log_plus_finite_support (x : F) :
    (fun w : FinitePlace F => Real.posLog (w x)).HasFiniteSupport := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Function.HasFiniteSupport]
  · refine (FinitePlace.hasFiniteMulSupport hx).subset fun w hw => ?_
    intro h1
    exact hw (by simp [h1])

theorem log_finite_place_has_finite_support_heights_valuations_kahler {x : F} (hx : x ≠ 0) :
    (fun w : FinitePlace F => Real.log (w x)).HasFiniteSupport := by
  refine (FinitePlace.hasFiniteMulSupport hx).subset fun w hw => ?_
  intro h1
  exact hw (by simp [h1])

theorem product_formula_logs_sum_to_zero {x : F} (hx : x ≠ 0) :
    ∑ v : InfinitePlace F, v.mult * Real.log (v x) + ∑ᶠ w : FinitePlace F, Real.log (w x) = 0 := by
  have h := congrArg Real.log (prod_abs_eq_one hx)
  have hpos : ∀ w : FinitePlace F, 0 < w x := fun w => (FinitePlace.pos_iff).2 hx
  rw [Real.log_one, Real.log_mul, Real.log_prod, Real.log_finprod hpos] at h
  · simpa [Real.log_pow] using h
  · intro v _
    exact pow_ne_zero _ ((_root_.map_ne_zero _).2 hx)
  · exact Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ ((_root_.map_ne_zero _).2 hx)
  · exact (finprod_induction (fun y : ℝ => 0 < y) one_pos (fun _ _ => mul_pos) hpos).ne'


theorem log_max_decomposition {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    Real.log (max a b) = Real.posLog (a / b) + Real.log b := by
  rcases le_or_gt a b with h | h
  · rw [max_eq_right h, (Real.posLog_eq_zero_iff _).2, zero_add]
    rw [abs_of_nonneg (div_nonneg ha hb.le)]
    exact (div_le_one hb).2 h
  · have ha' : 0 < a := hb.trans h
    rw [max_eq_left h.le, Real.posLog_eq_log, Real.log_div ha'.ne' hb.ne', sub_add_cancel]
    rw [abs_of_nonneg (div_nonneg ha hb.le)]
    exact (one_le_div hb).2 h.le

theorem finset_sum_has_finite_support {α β : Type} (T : Finset β) (f : β → α → ℝ)
    (h : ∀ c ∈ T, (f c).HasFiniteSupport) : (fun a => ∑ c ∈ T, f c a).HasFiniteSupport :=
  (T.finite_toSet.biUnion fun c hc => h c hc).subset fun a ha => by
    by_contra hn
    simp only [Set.mem_iUnion, Finset.mem_coe, Function.mem_support, not_exists, not_not] at hn
    exact ha (Finset.sum_eq_zero fun c hc => hn c hc)

theorem height_sum_decomposition_heights_valuations_kahler {ι : Type} (T : Finset ι) (g : ι → F) :
    ∑ v : InfinitePlace F, v.mult * ∑ c ∈ T, Real.posLog (v (g c)) +
      ∑ᶠ w : FinitePlace F, ∑ c ∈ T, Real.posLog (w (g c)) = ∑ c ∈ T, Height.logHeight₁ (g c) := by
  rw [finsum_sum_comm T _ fun c _ => log_plus_finite_support (g c)]
  simp_rw [Finset.mul_sum, logHeight₁_eq, Finset.sum_add_distrib]
  rw [Finset.sum_comm]

theorem logHeight1_ratio_bound {ι : Type} {x₁ x₂ : F} (h₂ : x₂ ≠ 0) (T : Finset ι) (g : ι → F) (Q : Finset F) (hQ : 0 ∉ Q) (a : InfinitePlace F → F)
    (b : FinitePlace F → F) (hb : ∀ w, b w ∈ Q) {L B : ℝ}
    (gauss_theta_result : ∀ v : InfinitePlace F, v x₁ ≤ Real.exp (L + B * ∑ c ∈ T, Real.posLog (v (g c))) * v (a v) ∧
      v x₂ ≤ Real.exp (L + B * ∑ c ∈ T, Real.posLog (v (g c))) * v (a v))
    (hfin : ∀ w : FinitePlace F, w x₁ ≤ Real.exp (B * ∑ c ∈ T, Real.posLog (w (g c))) * w (b w) ∧
      w x₂ ≤ Real.exp (B * ∑ c ∈ T, Real.posLog (w (g c))) * w (b w)) :
    Height.logHeight₁ (x₁ / x₂) ≤ finrank ℚ F * L + B * ∑ c ∈ T, Height.logHeight₁ (g c) +
      (∑ v : InfinitePlace F, v.mult * Real.log (v (a v)) + ∑ᶠ w : FinitePlace F, Real.log (w (b w))) := by
  have key : ∀ (u : AbsoluteValue F ℝ) (e q : ℝ), u x₁ ≤ Real.exp e * q → u x₂ ≤ Real.exp e * q →
      Real.posLog (u (x₁ / x₂)) + Real.log (u x₂) ≤ e + Real.log q := by
    intro u e q h1 h2
    have hu2 : 0 < u x₂ := u.pos h₂
    have hq : 0 < q := pos_of_mul_pos_right (hu2.trans_le h2) (Real.exp_pos e).le
    rw [map_div₀, ← log_max_decomposition (u.nonneg _) hu2, ← Real.log_exp e, ← Real.log_mul (Real.exp_pos e).ne' hq.ne']
    exact Real.log_le_log (lt_max_of_lt_right hu2) (max_le h1 h2)
  have H_product_rule := product_formula_logs_sum_to_zero h₂
  have h_sup_eq_one : (fun w : FinitePlace F => Real.posLog (w (x₁ / x₂))).HasFiniteSupport :=
    log_plus_finite_support _
  have h_sup_eq_max : (fun w : FinitePlace F => Real.log (w x₂)).HasFiniteSupport := log_finite_place_has_finite_support_heights_valuations_kahler h₂
  have has_finite_support_2 : (fun w : FinitePlace F => B * ∑ c ∈ T, Real.posLog (w (g c))).HasFiniteSupport :=
    Function.HasFiniteSupport.mul_right (fun _ => B)
      (finset_sum_has_finite_support T (fun c (w : FinitePlace F) => Real.posLog (w (g c))) fun c _ =>
        log_plus_finite_support (g c))
  have h_log_support_finite_2 : (fun w : FinitePlace F => Real.log (w (b w))).HasFiniteSupport := by
    refine (Q.finite_toSet.biUnion fun q hq => log_finite_place_has_finite_support_heights_valuations_kahler (fun h => hQ (h ▸ hq))).subset ?_
    intro w hw
    exact Set.mem_biUnion (hb w) hw
  have h_sum_log : ∑ᶠ w : FinitePlace F, (Real.posLog (w (x₁ / x₂)) + Real.log (w x₂)) ≤
      ∑ᶠ w : FinitePlace F, (B * ∑ c ∈ T, Real.posLog (w (g c)) + Real.log (w (b w))) :=
    finsum_le_finsum (h_sup_eq_one.add h_sup_eq_max) (has_finite_support_2.add h_log_support_finite_2) fun w => key w.1 _ _ (hfin w).1 (hfin w).2
  have sum_place_log_bound : ∑ v : InfinitePlace F, v.mult * (Real.posLog (v (x₁ / x₂)) + Real.log (v x₂)) ≤
      ∑ v : InfinitePlace F, v.mult * (L + B * ∑ c ∈ T, Real.posLog (v (g c)) + Real.log (v (a v))) :=
    Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (key v.1 _ _ (gauss_theta_result v).1 (gauss_theta_result v).2) (by positivity)
  rw [finsum_add_distrib (h_sup_eq_one) (h_sup_eq_max)] at h_sum_log
  rw [finsum_add_distrib has_finite_support_2 h_log_support_finite_2, ← mul_finsum] at h_sum_log
  simp only [mul_add, Finset.sum_add_distrib] at sum_place_log_bound
  have hd : ∑ v : InfinitePlace F, (v.mult : ℝ) * L = finrank ℚ F * L := by
    rw [← Finset.sum_mul]
    exact_mod_cast congrArg (fun n : ℕ => (n : ℝ) * L) InfinitePlace.sum_mult_eq
  have hΛ := height_sum_decomposition_heights_valuations_kahler T g
  have hB : ∑ v : InfinitePlace F, (v.mult : ℝ) * (B * ∑ c ∈ T, Real.posLog (v (g c))) =
      B * ∑ v : InfinitePlace F, v.mult * ∑ c ∈ T, Real.posLog (v (g c)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [logHeight₁_eq, ← hΛ]
  nlinarith [h_sum_log, sum_place_log_bound, H_product_rule, hd, hB]

end ramification_filtration


section Algebra
variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem exists_two_nonproportional_nonzero_elements [CharZero k] (h_deformation : basis_properties_conjecture) (𝓑 : witt_polynomial_data k K) (hg : 2 ≤ kaehler_differential_rank k K) :
    ∃ s₁ s₂ : K, kaehler_differential_condition_heights_valuations_kahler k 𝓑.t s₁ ∧ kaehler_differential_condition_heights_valuations_kahler k 𝓑.t s₂ ∧ s₁ ≠ 0 ∧ s₂ ≠ 0 ∧
      ∀ c : k, s₁ ≠ algebraMap k K c * s₂ := by
  obtain ⟨-, -, -, -, hbij⟩ := h_deformation k K 𝓑
  have hpos : 0 < finrank k (kaehler_differential_submodule_heights_valuations_kahler k K) := lt_of_lt_of_le (by norm_num) hg
  have := Module.finite_of_finrank_pos hpos
  set bs := Module.finBasis k (kaehler_differential_submodule_heights_valuations_kahler k K)
  have h1 : 1 < finrank k (kaehler_differential_submodule_heights_valuations_kahler k K) := lt_of_lt_of_le (by norm_num) hg
  let i₀ : Fin (finrank k (kaehler_differential_submodule_heights_valuations_kahler k K)) := ⟨0, hpos⟩
  let i₁ : Fin (finrank k (kaehler_differential_submodule_heights_valuations_kahler k K)) := ⟨1, h1⟩
  have hi : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  obtain ⟨s₁, hs₁⟩ := hbij.2 (bs i₀)
  obtain ⟨s₂, hs₂⟩ := hbij.2 (bs i₁)
  simp only at hs₁ hs₂
  refine ⟨s₁, s₂, ?_, ?_, ?_, ?_, ?_⟩
  · show s₁ • _ ∈ kaehler_differential_submodule_heights_valuations_kahler k K
    rw [hs₁]
    exact (bs i₀).2
  · show s₂ • _ ∈ kaehler_differential_submodule_heights_valuations_kahler k K
    rw [hs₂]
    exact (bs i₁).2
  · rintro rfl
    exact bs.ne_zero i₀ (Subtype.ext (by rw [← hs₁, zero_smul]; rfl))
  · rintro rfl
    exact bs.ne_zero i₁ (Subtype.ext (by rw [← hs₂, zero_smul]; rfl))
  · intro c hc
    have heq : bs i₀ = c • bs i₁ := by
      apply Subtype.ext
      rw [Submodule.coe_smul, ← hs₁, ← hs₂, hc, mul_smul, algebraMap_smul]
    have := congrArg (fun x => bs.repr x i₀) heq
    simp [Basis.repr_self, hi] at this

theorem ratio_transcendental_from_nonproportionality (hK : transcendental_extension_with_trivial_residues_heights_valuations_kahler k K) {s₁ s₂ : K} (hs₂ : s₂ ≠ 0)
    (hc : ∀ c : k, s₁ ≠ algebraMap k K c * s₂) : Transcendental k (s₁ / s₂) := by
  intro halg
  obtain ⟨c, hc'⟩ := hK.2 _ halg
  exact hc c (by rw [hc', div_mul_cancel₀ _ hs₂])

theorem adjoin_is_algebraic_over_K (hK : transcendental_extension_with_trivial_residues_heights_valuations_kahler k K) {r : K} (hr : Transcendental k r) :
    Algebra.IsAlgebraic k⟮r⟯ K := by
  obtain ⟨⟨t₀, ht₀, hfin⟩, -⟩ := hK
  have halg : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range fun _ : Unit => t₀)) K := by
    rw [Set.range_const]
    exact IntermediateField.isAlgebraic_adjoin_iff_top.1 (Algebra.IsAlgebraic.of_finite k⟮t₀⟯ K)
  have h₀ : IsTranscendenceBasis k fun _ : Unit => t₀ :=
    isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.2
      ⟨algebraicIndependent_unique_type_iff.2 ht₀, halg⟩
  have h₁ : IsTranscendenceBasis k fun _ : Unit => r :=
    (algebraicIndependent_unique_type_iff.2 hr).isTranscendenceBasis_of_trdeg_le_of_finite
      h₀.cardinalMk_eq_trdeg.symm.le
  have := h₁.isAlgebraic_field
  rwa [Set.range_const] at this

end Algebra

section Rational
variable {K : Type} [Field K] [CharZero K]

theorem is_algebraic_of_contains_rationals {k : Type} [Field k] [Algebra k K] {A : IntermediateField k K} {B : IntermediateField ℚ K}
    (h : ∀ x ∈ A, x ∈ B) {f : K} (hf : IsAlgebraic A f) : IsAlgebraic B f := by
  obtain ⟨p, hp, bounded_integral_power_and_root⟩ := hf
  let φ : A →+* B :=
    { toFun := fun x => ⟨x.1, h x.1 x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  have hinj : Function.Injective φ := fun x y hxy => Subtype.ext (congrArg (fun u : B => (u : K)) hxy)
  refine ⟨p.map φ, (Polynomial.map_ne_zero_iff hinj).2 hp, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  exact bounded_integral_power_and_root

theorem tensor_element_in_adjoin_range {σ : Type} (X : Base σ) [Algebra X.k K] {T : Set K}
    (hT : ∀ s, algebraMap X.k K (X.b s) ∈ T) (c : X.k) : algebraMap X.k K c ∈ IntermediateField.adjoin ℚ T := by
  set φ := (algebraMap X.k K).toRatAlgHom
  have hc : c ∈ IntermediateField.adjoin ℚ (Set.range X.b) := by rw [X.adjoin_eq]; trivial
  have is_unit_preserved_under_ring_map : φ c ∈ (IntermediateField.adjoin ℚ (Set.range X.b)).map φ := ⟨c, hc, rfl⟩
  rw [IntermediateField.adjoin_map] at is_unit_preserved_under_ring_map
  refine IntermediateField.adjoin.mono ℚ _ _ ?_ is_unit_preserved_under_ring_map
  rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
  exact hT s

end Rational

section Choice
variable {k K F : Type} [Field k] [Field K] [Algebra k K] [Field F]

def sum_pos_log_abs_val (z : valuation_data_diophantine_approximation_framework_2 K F) (S : Finset k) (w : AbsoluteValue F ℝ) : ℝ :=
  ∑ c ∈ S, Real.posLog (w (z.val (algebraMap k K c)))

theorem sum_pos_log_nonneg (z : valuation_data_diophantine_approximation_framework_2 K F) (S : Finset k) (w : AbsoluteValue F ℝ) : 0 ≤ sum_pos_log_abs_val z S w :=
  Finset.sum_nonneg fun _ _ => Real.posLog_nonneg

theorem abs_val_bounded_by_exp_sum (z : valuation_data_diophantine_approximation_framework_2 K F) (S : Finset k) (w : AbsoluteValue F ℝ) {c : k} (hc : c ∈ S) :
    w (z.val (algebraMap k K c)) ≤ Real.exp (sum_pos_log_abs_val z S w) := by
  set x := w (z.val (algebraMap k K c))
  have hx : x ≤ Real.exp (Real.posLog x) := by
    rcases le_or_gt x 0 with h | h
    · exact h.trans (Real.exp_pos _).le
    · calc x = Real.exp (Real.log x) := (Real.exp_log h).symm
        _ ≤ Real.exp (Real.posLog x) := Real.exp_le_exp.2 (by
          simp only [Real.posLog_def, Pi.sup_apply, Pi.zero_apply]; exact le_max_right _ _)
  exact hx.trans (Real.exp_le_exp.2 (Finset.single_le_sum (f := fun c => Real.posLog (w (z.val (algebraMap k K c))))
    (fun _ _ => Real.posLog_nonneg) hc))

theorem place_bound_via_derivation [NumberField F] (D : Derivation k K K) {A : Type} (s : A → K) (Ξ : Finset K) (S : Finset k) (N : ℕ)
    (z : valuation_data_diophantine_approximation_framework_2 K F)
    (h₁ : ∀ (w : AbsoluteValue F ℝ) (ν : ℝ), 1 ≤ ν → (∀ c ∈ S, w (z.val (algebraMap k K c)) ≤ ν) →
      ∃ u ∈ Ξ, ∀ a, w (z.val (s a)) ≤ N * ν ^ N * w (z.val (D u / u)))
    (h₂ : ∀ O : ValuationSubring F, (∀ c ∈ S, z.val (algebraMap k K c) ∈ O) → ∃ u ∈ Ξ,
      O.valuation (z.val u) = 1 ∧ (∀ a, z.val (s a / D u) ∈ O) ∧
        ∀ a b, z.val ((s a * D (s b) - s b * D (s a)) / D u ^ 3) ∈ O)
    (hA : ∀ u ∈ Ξ, u ∈ z.A ∧ u⁻¹ ∈ z.A ∧ D u ∈ z.A ∧ (D u)⁻¹ ∈ z.A ∧ D u ≠ 0) (hs : ∀ a, s a ∈ z.A) :
    (∀ v : InfinitePlace F, ∃ u ∈ Ξ, ∀ a, v (z.val (s a)) ≤
      Real.exp (Real.log (N + 1) + (Real.log (N + 1) / Real.log 2 + (N + 1)) * sum_pos_log_abs_val z S v.1) *
        v (z.val (D u / u))) ∧
    ∀ w : FinitePlace F, ∃ u ∈ Ξ, (∀ a, w (z.val (s a)) ≤
      Real.exp ((Real.log (N + 1) / Real.log 2 + (N + 1)) * sum_pos_log_abs_val z S w.1) * w (z.val (D u / u))) ∧
        ((∀ c ∈ S, w (z.val (algebraMap k K c)) ≤ 1) → w (z.val u) = 1) := by
  set B := Real.log (N + 1) / Real.log 2 + (N + 1)
  have linear_le_tower : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h_mem_cast : 0 ≤ Real.log (N + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
  have hNB : (N : ℝ) + 1 ≤ B := le_add_of_nonneg_left (div_nonneg h_mem_cast linear_le_tower.le)
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have first : ∀ (w : AbsoluteValue F ℝ), ∃ u ∈ Ξ, ∀ a, w (z.val (s a)) ≤
      Real.exp (Real.log (N + 1) + N * sum_pos_log_abs_val z S w) * w (z.val (D u / u)) := by
    intro w
    have hΛ := sum_pos_log_nonneg z S w
    obtain ⟨u, hu, hb⟩ := h₁ w (Real.exp (sum_pos_log_abs_val z S w)) (Real.one_le_exp hΛ)
      fun c hc => abs_val_bounded_by_exp_sum z S w hc
    refine ⟨u, hu, fun a => (hb a).trans (mul_le_mul_of_nonneg_right ?_ (w.nonneg _))⟩
    rw [Real.exp_add, Real.exp_log (by linarith), ← Real.exp_nat_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  refine ⟨fun v => ?_, fun w => ?_⟩
  · obtain ⟨u, hu, hb⟩ := first v.1
    refine ⟨u, hu, fun a => (hb a).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (v.1.nonneg _))⟩
    have := sum_pos_log_nonneg z S v.1
    nlinarith
  · by_cases cone_satisfaction : ∀ c ∈ S, w (z.val (algebraMap k K c)) ≤ 1
    · have hΛ : sum_pos_log_abs_val z S w.1 = 0 := Finset.sum_eq_zero fun c hc => (Real.posLog_eq_zero_iff _).2
        (by rw [abs_of_nonneg (w.1.nonneg _)]; exact cone_satisfaction c hc)
      obtain ⟨u, hu, complex_sign_to_zmod2, log_height_division_bound, -⟩ := h₂ (finite_place_valuation_subring_finite_place_valuation_bounds_3 w) fun c hc => mem_finite_place_valuation_subring_iff.2 (cone_satisfaction c hc)
      obtain ⟨hu₁, hu₂, hu₃, hu₄, h_dual_deriv_2⟩ := hA u hu
      have hu0 : u ≠ 0 := by rintro rfl; exact h_dual_deriv_2 (map_zero D)
      have norm_ne_zero_x : z.val u ≠ 0 := (rel_inv_eq_inv_val z hu₁ hu₂ hu0).2
      have h_val_nonzero : z.val (D u) ≠ 0 := (rel_inv_eq_inv_val z hu₃ hu₄ h_dual_deriv_2).2
      have hunit : w (z.val u) = 1 := by
        have hm : z.val u ∈ finite_place_valuation_subring_finite_place_valuation_bounds_3 w := (ValuationSubring.valuation_le_one_iff _ _).1 complex_sign_to_zmod2.le
        have hm' : (z.val u)⁻¹ ∈ finite_place_valuation_subring_finite_place_valuation_bounds_3 w :=
          (ValuationSubring.valuation_le_one_iff _ _).1 (by rw [map_inv₀, complex_sign_to_zmod2, inv_one])
        rw [mem_finite_place_valuation_subring_iff] at hm hm'
        rw [map_inv₀] at hm'
        exact le_antisymm hm ((inv_le_one₀ ((FinitePlace.pos_iff).2 norm_ne_zero_x)).1 hm')
      refine ⟨u, hu, fun a => ?_, fun _ => hunit⟩
      have ha := mem_finite_place_valuation_subring_iff.1 (log_height_division_bound a)
      rw [valuation_map_div z (hs a) hu₃ hu₄ h_dual_deriv_2, map_div₀, div_le_one ((FinitePlace.pos_iff).2 h_val_nonzero)] at ha
      rw [hΛ, mul_zero, Real.exp_zero, one_mul, valuation_map_div z hu₃ hu₁ hu₂ hu0, map_div₀, hunit, div_one]
      exact ha
    · push Not at cone_satisfaction
      obtain ⟨c, hc, hc1⟩ := cone_satisfaction
      have h2 : Real.log 2 ≤ sum_pos_log_abs_val z S w.1 := by
        have hx := finite_place_value_gt_one_implies_ge_two hc1
        calc Real.log 2 ≤ Real.log (w (z.val (algebraMap k K c))) := Real.log_le_log two_pos hx
          _ = Real.posLog (w (z.val (algebraMap k K c))) :=
              (Real.posLog_eq_log (le_abs.2 (Or.inl hc1.le))).symm
          _ ≤ sum_pos_log_abs_val z S w.1 := Finset.single_le_sum (f := fun c => Real.posLog (w (z.val (algebraMap k K c))))
              (fun _ _ => Real.posLog_nonneg) hc
      obtain ⟨u, hu, hb⟩ := first w.1
      refine ⟨u, hu, fun a => (hb a).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (w.1.nonneg _)),
        fun h => absurd (h c hc) (not_le.2 hc1)⟩
      have log_height_division_bound : Real.log (N + 1) ≤ Real.log (N + 1) / Real.log 2 * sum_pos_log_abs_val z S w.1 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ linear_le_tower]
        exact mul_le_mul_of_nonneg_left h2 h_mem_cast
      have := sum_pos_log_nonneg z S w.1
      simp only [B]
      nlinarith

end Choice

end finite_place_valuation_bounds

open finite_place_valuation_bounds in
theorem main_theorem_instance_heights_valuations_kahler_2 : finite_place_valuation_bounds := by
  classical
  intro h_deformation hcover h_log_height_sum σ _ X K _ _ 𝓑 y hK hg
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap X.k K).injective
  obtain ⟨s₁, s₂, hr₁, hr₂, hs₁, hs₂, kernel_nonzero⟩ := exists_two_nonproportional_nonzero_elements h_deformation 𝓑 hg
  have halg : Algebra.IsAlgebraic X.k⟮s₁ / s₂⟯ K := adjoin_is_algebraic_over_K hK (ratio_transcendental_from_nonproportionality hK hs₂ kernel_nonzero)
  let Y : Option σ → K := fun i => i.elim (s₁ / s₂) fun s => algebraMap X.k K (X.b s)
  let Y₀ : σ → K := fun s => algebraMap X.k K (X.b s)
  have hsub : ∀ x ∈ X.k⟮s₁ / s₂⟯, x ∈ IntermediateField.adjoin ℚ (Set.range Y) := by
    intro x hx
    have hx' : x ∈ (X.k⟮s₁ / s₂⟯).toSubfield := hx
    rw [IntermediateField.adjoin_toSubfield] at hx'
    have key : Set.range (algebraMap X.k K) ∪ {s₁ / s₂} ⊆
        ((IntermediateField.adjoin ℚ (Set.range Y)).toSubfield : Set K) := by
      rintro _ (⟨c, rfl⟩ | h)
      · exact tensor_element_in_adjoin_range X (T := Set.range Y)
          (fun s => Set.mem_range_self (some s)) c
      · rw [Set.mem_singleton_iff.1 h]
        exact subset_adjoin ℚ (Set.range Y) (Set.mem_range_self none)
    exact Subfield.closure_le.2 key hx'
  have hY : ∀ f : K, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range Y)) f :=
    fun f => is_algebraic_of_contains_rationals hsub (halg.isAlgebraic f)
  obtain ⟨h_partition_3, partition_data, h_c_le_t, hbt⟩ := h_log_height_sum K (Option σ) Y 𝓑.t (hY _)
  obtain ⟨h_perm_coding, permutation_coding_structure, h_extend_poly_y, hby⟩ := h_log_height_sum K (Option σ) Y y (hY _)
  have hc : ∀ c : X.k, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range Y₀)) (algebraMap X.k K c) := fun c =>
    isAlgebraic_algebraMap (⟨_, tensor_element_in_adjoin_range X (T := Set.range Y₀)
      (fun s => Set.mem_range_self s) c⟩ : IntermediateField.adjoin ℚ (Set.range Y₀))
  choose h_integral_valuation_lift integral_valuation_lift h_divisibility hbc using fun c => h_log_height_sum K σ Y₀ (algebraMap X.k K c) (hc c)
  obtain ⟨Ξ, h_cover_prop, S, N, h_stabilizer_3, hcov⟩ := hcover X.k K 𝓑.D 𝓑.t hK 𝓑.det_t_eq_one (Fin 2) ![s₁, s₂] (by
    intro a
    fin_cases a
    exacts [hr₁, hr₂])
  set B : ℝ := Real.log (N + 1) / Real.log 2 + (N + 1) with b_def
  set P : ℝ := ∑ c ∈ S, integral_valuation_lift c with h_p_def_2
  have linear_le_tower : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h_mem_cast : 0 ≤ Real.log (N + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
  have hB : 0 ≤ B := by positivity
  have hP : 0 ≤ P := Finset.sum_nonneg fun c _ => h_divisibility c
  refine ⟨Ξ, h_cover_prop ∪ h_partition_3 ∪ h_perm_coding ∪ S.biUnion h_integral_valuation_lift ∪ {s₁, s₂, s₂⁻¹} ∪
    Ξ.biUnion (fun u => {u, u⁻¹, 𝓑.D u, (𝓑.D u)⁻¹}), S.erase 0, (partition_data + permutation_coding_structure) * (2 + Real.log (N + 1) + B * P), h_stabilizer_3,
    Finset.notMem_erase 0 S, by positivity, ?_⟩
  intro F _ _ z E S' hz hE hS' h_j_bound_2
  have hmem : ∀ g, g ∈ h_cover_prop ∪ h_partition_3 ∪ h_perm_coding ∪ S.biUnion h_integral_valuation_lift ∪ {s₁, s₂, s₂⁻¹} ∪
      Ξ.biUnion (fun u => {u, u⁻¹, 𝓑.D u, (𝓑.D u)⁻¹}) → g ∈ z.A := hz.1
  have hA : ∀ u ∈ Ξ, u ∈ z.A ∧ u⁻¹ ∈ z.A ∧ 𝓑.D u ∈ z.A ∧ (𝓑.D u)⁻¹ ∈ z.A ∧ 𝓑.D u ≠ 0 := by
    intro u hu
    refine ⟨hmem _ ?_, hmem _ ?_, hmem _ ?_, hmem _ ?_, h_stabilizer_3 u hu⟩ <;>
      exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨u, hu, by simp⟩)
  have h_mem_set_3 : s₁ ∈ z.A := hmem _ (by simp)
  have s2_in_z : s₂ ∈ z.A := hmem _ (by simp)
  have h_inv_in_set_3 : s₂⁻¹ ∈ z.A := hmem _ (by simp)
  have hsA : ∀ a, ![s₁, s₂] a ∈ z.A := by
    intro a
    fin_cases a
    exacts [h_mem_set_3, s2_in_z]
  obtain ⟨h₁, h₂⟩ := hcov F z fun g hg => hmem g (by simp only [Finset.mem_union]; exact Or.inl (Or.inl (Or.inl
    (Or.inl (Or.inl hg)))))
  obtain ⟨gauss_theta_result, hfin⟩ := place_bound_via_derivation 𝓑.D ![s₁, s₂] Ξ S N z h₁ h₂ hA hsA
  choose pi_pow_mem_A h_u_leq_abs_a bound_le_t using gauss_theta_result
  choose block_determinant_construction huF hbF hunit using hfin
  have aeval_homogeneous_scaling_span_integrality_transcendence := h_j_bound_2 (fun _ v => pi_pow_mem_A v) (fun _ w => block_determinant_construction w) (fun _ v => h_u_leq_abs_a v) (fun _ w => huF w) (by
    intro w hw _
    apply hunit w
    intro c hc
    by_cases h0 : c = 0
    · subst h0
      rw [map_zero, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations, map_zero]
      exact zero_le_one
    · exact (hw _ (hS' c (Finset.mem_erase.2 ⟨h0, hc⟩))).le)
  simp only [Finset.univ_unique, Finset.sum_singleton, normalized_log_sum_heights_valuations_kahler] at aeval_homogeneous_scaling_span_integrality_transcendence
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [div_le_iff₀ hd] at aeval_homogeneous_scaling_span_integrality_transcendence
  have hz₂ : z.val s₂ ≠ 0 := (rel_inv_eq_inv_val z s2_in_z h_inv_in_set_3 hs₂).2
  have hQ : (0 : F) ∉ Ξ.image fun u => z.val (𝓑.D u / u) := by
    rw [Finset.mem_image]
    rintro ⟨u, hu, h0⟩
    obtain ⟨hu₁, hu₂, hu₃, hu₄, h_dual_deriv_2⟩ := hA u hu
    have hu0 : u ≠ 0 := by
      rintro rfl
      exact h_dual_deriv_2 (map_zero _)
    rw [valuation_map_div z hu₃ hu₁ hu₂ hu0] at h0
    exact div_ne_zero (rel_inv_eq_inv_val z hu₃ hu₄ h_dual_deriv_2).2 (rel_inv_eq_inv_val z hu₁ hu₂ hu0).2 h0
  have h_ratio_in_oval := logHeight1_ratio_bound hz₂ S (fun c => z.val (algebraMap X.k K c)) _ hQ
    (fun v => z.val (𝓑.D (pi_pow_mem_A v) / pi_pow_mem_A v)) (fun w => z.val (𝓑.D (block_determinant_construction w) / block_determinant_construction w))
    (fun w => Finset.mem_image_of_mem _ (huF w)) (L := Real.log (N + 1)) (B := B)
    (fun v => ⟨bound_le_t v 0, bound_le_t v 1⟩) (fun w => ⟨hbF w 0, hbF w 1⟩)
  replace h_ratio_in_oval : Height.logHeight₁ (z.val (s₁ / s₂)) ≤ finrank ℚ F * Real.log (N + 1) +
      B * ∑ c ∈ S, Height.logHeight₁ (z.val (algebraMap X.k K c)) +
      (∑ v : InfinitePlace F, v.mult * Real.log (v (z.val (𝓑.D (pi_pow_mem_A v) / pi_pow_mem_A v))) +
        ∑ᶠ w : FinitePlace F, Real.log (w (z.val (𝓑.D (block_determinant_construction w) / block_determinant_construction w)))) := by
    rw [valuation_map_div z h_mem_set_3 s2_in_z h_inv_in_set_3 hs₂]
    exact h_ratio_in_oval
  have h_approx_bound_10 : ∀ x : F, Height.logHeight₁ x = finrank ℚ F * ht x := by
    intro x
    simp only [ht]
    field_simp
  simp only [h_approx_bound_10, ← Finset.mul_sum] at h_ratio_in_oval
  have hR : ht (z.val (s₁ / s₂)) ≤ Real.log (N + 1) + B * ∑ c ∈ S, ht (z.val (algebraMap X.k K c)) + E := by
    refine le_of_mul_le_mul_left ?_ hd
    nlinarith [h_ratio_in_oval, aeval_homogeneous_scaling_span_integrality_transcendence]
  have ht_nonneg : ∀ x : F, 0 ≤ ht x := fun x => div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)
  set H := ∑ s, ht (z.val (algebraMap X.k K (X.b s))) with h_height_def
  have hH : 0 ≤ H := Finset.sum_nonneg fun s _ => ht_nonneg _
  have imag_lower_bound : ∑ c ∈ S, ht (z.val (algebraMap X.k K c)) ≤ P * (1 + H) := by
    rw [h_p_def_2, Finset.sum_mul]
    refine Finset.sum_le_sum fun c hc => hbc c F z ⟨fun g hg => hmem g ?_, hz.2⟩
    simp only [Finset.mem_union]
    exact Or.inl (Or.inl (Or.inr (Finset.mem_biUnion.2 ⟨c, hc, hg⟩)))
  have h_height_sum_eq : ∑ i, ht (z.val (Y i)) = ht (z.val (s₁ / s₂)) + H := by
    rw [Fintype.sum_option]
    rfl
  have h_mem_union := hbt F z ⟨fun g hg => hmem g (by simp only [Finset.mem_union]; exact Or.inl (Or.inl (Or.inl
    (Or.inl (Or.inr hg))))), hz.2⟩
  have eval_ne_zero_2 := hby F z ⟨fun g hg => hmem g (by simp only [Finset.mem_union]; exact Or.inl (Or.inl (Or.inl
    (Or.inr hg)))), hz.2⟩
  rw [h_height_sum_eq] at h_mem_union eval_ne_zero_2
  have h_matrix_action : 0 ≤ B * P := mul_nonneg hB hP
  have h_poly_identity : 1 + (ht (z.val (s₁ / s₂)) + H) ≤ (2 + Real.log (N + 1) + B * P) * (1 + H + E) := by
    have h1 : B * ∑ c ∈ S, ht (z.val (algebraMap X.k K c)) ≤ B * (P * (1 + H)) := mul_le_mul_of_nonneg_left imag_lower_bound hB
    nlinarith [mul_nonneg h_mem_cast (add_nonneg hH hE), mul_nonneg h_matrix_action hE]
  calc ht (z.val 𝓑.t) + ht (z.val y) ≤ (partition_data + permutation_coding_structure) * (1 + (ht (z.val (s₁ / s₂)) + H)) := by nlinarith
    _ ≤ (partition_data + permutation_coding_structure) * ((2 + Real.log (N + 1) + B * P) * (1 + H + E)) :=
        mul_le_mul_of_nonneg_left h_poly_identity (add_nonneg h_c_le_t h_extend_poly_y)
    _ = (partition_data + permutation_coding_structure) * (2 + Real.log (N + 1) + B * P) * (1 + H + E) := by ring

end valuation_height_bounds_4.heights_valuations_kahler
