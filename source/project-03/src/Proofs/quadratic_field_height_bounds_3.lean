module

public import Proofs.quadratic_field_height_bounds_5

noncomputable section

namespace valuation_height_bounds_3.quadratic_field_height_bounds

open NumberField Height IsDedekindDomain Real Module diophantine_approximation_height_bounds valuation_height_bounds_3.mordell_heights_and_laurent_derivatives

variable {L : Type} [Field L] [NumberField L]

private theorem valuation_inverse_gt_one {x : L} (hx : x ≠ 0) {v : HeightOneSpectrum (𝓞 L)}
    (h : v.valuation L x < 1) : 1 < v.valuation L x⁻¹ := by
  rw [map_inv₀]
  by_contra hle
  push Not at hle
  have h1 : v.valuation L x * (v.valuation L x)⁻¹ = 1 :=
    mul_inv_cancel₀ ((Valuation.ne_zero_iff _).mpr hx)
  have h2 : v.valuation L x * (v.valuation L x)⁻¹ ≤ v.valuation L x * 1 := by gcongr
  rw [h1, mul_one] at h2
  exact lt_irrefl _ (lt_of_le_of_lt h2 h)

private theorem finite_place_mk_injective_quadratic_field_height_bounds :
    Function.Injective (FinitePlace.mk : HeightOneSpectrum (𝓞 L) → FinitePlace L) := by
  intro a b h
  have := congrArg FinitePlace.maximalIdeal h
  rwa [FinitePlace.maximalIdeal_mk, FinitePlace.maximalIdeal_mk] at this

private theorem valuation_nonunit_finite {x : L} (hx : x ≠ 0) :
    {v : HeightOneSpectrum (𝓞 L) | v.valuation L x ≠ 1}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 L) x).union
    (HeightOneSpectrum.Support.finite (𝓞 L) x⁻¹)).subset ?_
  intro v boolean_component_weight
  simp only [Set.mem_ofPred_eq] at boolean_component_weight
  simp only [Set.mem_union, HeightOneSpectrum.Support, Set.mem_ofPred_eq]
  rcases lt_or_gt_of_ne boolean_component_weight with h | h
  · exact Or.inr (valuation_inverse_gt_one hx h)
  · exact Or.inl h

private theorem abs_norm_le_finite_place_inv {x : L} (hx : x ≠ 0) (v : HeightOneSpectrum (𝓞 L))
    (boolean_component_weight : v.valuation L x < 1) :
    (Ideal.absNorm v.asIdeal : ℝ) ≤ FinitePlace.mk v x⁻¹ := by
  have kernel_nonzero : v.valuation L x⁻¹ ≠ 0 := (Valuation.ne_zero_iff _).mpr (inv_ne_zero hx)
  have hgt : 1 < v.valuation L x⁻¹ := valuation_inverse_gt_one hx boolean_component_weight
  have hu : 1 < WithZero.unzero kernel_nonzero := by
    rw [← WithZero.coe_lt_coe, WithZero.coe_unzero]
    simpa using hgt
  have hn : (1 : ℤ) ≤ Multiplicative.toAdd (WithZero.unzero kernel_nonzero) := by
    have := Multiplicative.toAdd_lt.mpr hu
    simp only [toAdd_one] at this
    omega
  have hN : (1 : ℝ) ≤ Ideal.absNorm v.asIdeal := by
    exact_mod_cast Nat.pos_of_ne_zero (fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h))
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ kernel_nonzero]
  push_cast
  calc (Ideal.absNorm v.asIdeal : ℝ) = (Ideal.absNorm v.asIdeal : ℝ) ^ (1 : ℤ) :=
        (zpow_one _).symm
    _ ≤ _ := zpow_le_zpow_right₀ hN hn

private theorem sum_log_abs_norm_bounded_by_log_height {y : L} (hy : y ≠ 0) :
    ∑ᶠ (v : HeightOneSpectrum (𝓞 L)) (_ : v.valuation L y < 1),
      Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ logHeight₁ y := by
  classical
  have hS : {v : HeightOneSpectrum (𝓞 L) | v.valuation L y < 1}.Finite :=
    (valuation_nonunit_finite hy).subset (fun v boolean_component_weight => ne_of_lt boolean_component_weight)
  have norm_nonneg_z : y⁻¹ ≠ 0 := inv_ne_zero hy
  have hf1 : ∀ w : FinitePlace L, 1 ≤ max (w y⁻¹) 1 := fun w => le_max_right _ _
  have hfin : (Function.mulSupport fun w : FinitePlace L => max (w y⁻¹) 1).Finite := by
    refine (FinitePlace.hasFiniteMulSupport norm_nonneg_z).subset ?_
    intro w hw
    simp only [Function.mem_mulSupport] at hw ⊢
    intro h
    apply hw
    simp [h]
  have hinj : Set.InjOn (FinitePlace.mk : HeightOneSpectrum (𝓞 L) → FinitePlace L)
      {v : HeightOneSpectrum (𝓞 L) | v.valuation L y < 1} := finite_place_mk_injective_quadratic_field_height_bounds.injOn
  have H_product_rule : (∏ᶠ w : FinitePlace L, max (w y⁻¹) 1) =
      ∏ w ∈ hS.toFinset.image FinitePlace.mk ∪ hfin.toFinset, max (w y⁻¹) 1 := by
    refine finprod_eq_prod_of_mulSupport_subset _ ?_
    intro w hw
    simp only [Finset.coe_union, Set.mem_union, Set.Finite.coe_toFinset]
    exact Or.inr hw
  calc ∑ᶠ (v : HeightOneSpectrum (𝓞 L)) (_ : v.valuation L y < 1),
        Real.log (Ideal.absNorm v.asIdeal : ℝ)
      = ∑ v ∈ hS.toFinset, Real.log (Ideal.absNorm v.asIdeal : ℝ) :=
        finsum_mem_eq_finite_toFinset_sum _ hS
    _ ≤ ∑ v ∈ hS.toFinset, Real.log (max (FinitePlace.mk v y⁻¹) 1) := by
        apply Finset.sum_le_sum
        intro v boolean_component_weight
        have h_mem_set_5 : v.valuation L y < 1 := hS.mem_toFinset.mp boolean_component_weight
        have hN : (0 : ℝ) < Ideal.absNorm v.asIdeal := by
          exact_mod_cast Nat.pos_of_ne_zero (fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h))
        exact Real.log_le_log hN ((abs_norm_le_finite_place_inv hy v h_mem_set_5).trans (le_max_left _ _))
    _ = ∑ w ∈ hS.toFinset.image FinitePlace.mk, Real.log (max (w y⁻¹) 1) := by
        rw [Finset.sum_image]
        intro a ha b hb h
        exact hinj (hS.mem_toFinset.mp ha) (hS.mem_toFinset.mp hb) h
    _ ≤ ∑ w ∈ hS.toFinset.image FinitePlace.mk ∪ hfin.toFinset, Real.log (max (w y⁻¹) 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
          (fun w _ _ => Real.log_nonneg (hf1 w))
    _ = Real.log (∏ᶠ w : FinitePlace L, max (w y⁻¹) 1) := by
        rw [H_product_rule, Real.log_prod]
        intro w _
        exact (lt_of_lt_of_le zero_lt_one (hf1 w)).ne'
    _ ≤ logHeight₁ y := by
        rw [← logHeight₁_inv y]
        change _ ≤ Real.log (mulHeight₁ y⁻¹)
        rw [NumberField.mulHeight₁_eq]
        have hA : 1 ≤ ∏ v : InfinitePlace L, max (v y⁻¹) 1 ^ v.mult :=
          Finset.prod_induction _ (fun a => 1 ≤ a)
            (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb)
            le_rfl (fun v _ => one_le_pow₀ (le_max_right _ _))
        have hB : 0 < ∏ᶠ w : FinitePlace L, max (w y⁻¹) 1 := by
          rw [H_product_rule]
          exact Finset.prod_pos (fun w _ => lt_of_lt_of_le zero_lt_one (hf1 w))
        exact Real.log_le_log hB (le_mul_of_one_le_left hB.le hA)

private theorem finsum_le_sum_finsum_cover {α ι : Type} [Fintype ι] (f : α → ℝ)
    (hf : ∀ a, 0 ≤ f a) (P : α → Prop) (Q : ι → α → Prop) (hQ : ∀ i, {a | Q i a}.Finite)
    (hPQ : ∀ a, P a → ∃ i, Q i a) :
    ∑ᶠ (a) (_ : P a), f a ≤ ∑ i, ∑ᶠ (a) (_ : Q i a), f a := by
  classical
  set T : Finset α := Finset.univ.biUnion fun i => (hQ i).toFinset with hT
  have h_algebra_map_in_e : ∀ i a, Q i a → a ∈ T := fun i a h => by
    rw [hT, Finset.mem_biUnion]
    exact ⟨i, Finset.mem_univ _, (hQ i).mem_toFinset.mpr h⟩
  have hP : ∑ᶠ (a) (_ : P a), f a = ∑ a ∈ T.filter P, f a := by
    refine finsum_cond_eq_sum_of_cond_iff f (fun {a} _ => ?_)
    rw [Finset.mem_filter]
    refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
    obtain ⟨i, hi⟩ := hPQ a h
    exact h_algebra_map_in_e i a hi
  have hQi : ∀ i, ∑ᶠ (a) (_ : Q i a), f a = ∑ a ∈ T, if Q i a then f a else 0 := by
    intro i
    rw [← Finset.sum_filter]
    refine finsum_cond_eq_sum_of_cond_iff f (fun {a} _ => ?_)
    rw [Finset.mem_filter]
    exact ⟨fun h => ⟨h_algebra_map_in_e i a h, h⟩, fun h => h.2⟩
  rw [hP, Finset.sum_congr rfl (fun i _ => hQi i), Finset.sum_comm]
  calc ∑ a ∈ T.filter P, f a ≤ ∑ a ∈ T, f a :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun a _ _ => hf a)
    _ ≤ ∑ a ∈ T, ∑ i, if Q i a then f a else 0 := by
        refine Finset.sum_le_sum fun a ha => ?_
        rw [hT, Finset.mem_biUnion] at ha
        obtain ⟨i, -, hi⟩ := ha
        have hi' : Q i a := (hQ i).mem_toFinset.mp hi
        calc f a = if Q i a then f a else 0 := by simp [hi']
          _ ≤ _ := Finset.single_le_sum (f := fun j => if Q j a then f a else 0)
              (fun j _ => by split_ifs <;> simp [hf a]) (Finset.mem_univ i)

private theorem log_abs_norm_nonneg_quadratic_field_height_bounds (v : HeightOneSpectrum (𝓞 L)) :
    0 ≤ Real.log (Ideal.absNorm v.asIdeal : ℝ) :=
  Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr
      (fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)))

private theorem valuation_inverse_lt_one_quadratic_field_height_bounds {t : L} {v : HeightOneSpectrum (𝓞 L)}
    (h : 1 < v.valuation L t) : v.valuation L t⁻¹ < 1 := by
  rw [map_inv₀]
  exact inv_lt_one_of_one_lt₀ h

private theorem sum_log_abs_norm_le_two_log_height {t : L} (ht : t ≠ 0) :
    ∑ᶠ (v : HeightOneSpectrum (𝓞 L)) (_ : v.valuation L t ≠ 1),
      Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ 2 * logHeight₁ t := by
  have hfin : ∀ s : L, s ≠ 0 → {v : HeightOneSpectrum (𝓞 L) | v.valuation L s < 1}.Finite :=
    fun s hs => (valuation_nonunit_finite hs).subset (fun v boolean_component_weight => ne_of_lt boolean_component_weight)
  have hcov := finsum_le_sum_finsum_cover (fun v : HeightOneSpectrum (𝓞 L) =>
      Real.log (Ideal.absNorm v.asIdeal : ℝ)) log_abs_norm_nonneg_quadratic_field_height_bounds
    (fun v => v.valuation L t ≠ 1)
    (fun (b : Bool) v => v.valuation L (if b then t else t⁻¹) < 1)
    (fun b => by
      cases b with
      | false => exact hfin _ (inv_ne_zero ht)
      | true => exact hfin _ ht)
    (fun v boolean_component_weight => by
      rcases lt_or_gt_of_ne boolean_component_weight with h | h
      · exact ⟨true, by simpa using h⟩
      · exact ⟨false, by simpa using valuation_inverse_lt_one_quadratic_field_height_bounds h⟩)
  refine hcov.trans ?_
  rw [Fintype.sum_bool]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  have h1 := sum_log_abs_norm_bounded_by_log_height ht
  have h2 := sum_log_abs_norm_bounded_by_log_height (inv_ne_zero ht)
  rw [logHeight₁_inv] at h2
  linarith


public theorem sum_bound_linear_heights : sum_bound_linear := by
  intro L _ _ N e he
  classical
  set g : Fin N × Fin N → L := fun p => if p.1 = p.2 then e p.1 else e p.1 - e p.2 with hg
  have hg0 : ∀ p, g p ≠ 0 := by
    rintro ⟨a, b⟩
    simp only [hg]
    split_ifs with h
    · exact he.2 a
    · exact sub_ne_zero.mpr (fun h' => h (he.1 h'))
  have hcov := finsum_le_sum_finsum_cover (fun v : HeightOneSpectrum (𝓞 L) =>
      Real.log (Ideal.absNorm v.asIdeal : ℝ)) log_abs_norm_nonneg_quadratic_field_height_bounds
    (fun v => ¬ unit_valuation_at_e e v) (fun p v => v.valuation L (g p) ≠ 1)
    (fun p => valuation_nonunit_finite (hg0 p))
    (fun v boolean_component_weight => by
      unfold unit_valuation_at_e at boolean_component_weight
      push Not at boolean_component_weight
      obtain ⟨a, ha⟩ := boolean_component_weight
      by_cases h1 : v.valuation L (e a) = 1
      · obtain ⟨b, hab, hb⟩ := ha h1
        exact ⟨(a, b), by simpa [hg, hab] using hb⟩
      · exact ⟨(a, a), by simpa [hg] using h1⟩)
  have hD : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hgp : ∀ p : Fin N × Fin N, logHeight₁ (g p) ≤
      (finrank ℚ L : ℝ) * Real.log 2 + logHeight₁ (e p.1) + logHeight₁ (e p.2) := by
    rintro ⟨a, b⟩
    have ha := zero_le_logHeight₁ (e a)
    have hb := zero_le_logHeight₁ (e b)
    have h2 : 0 ≤ (finrank ℚ L : ℝ) * Real.log 2 := by positivity
    simp only [hg]
    split_ifs
    · linarith
    · have := logHeight₁_sub_le (e a) (e b)
      rwa [NumberField.totalWeight_eq_finrank] at this
  set S := ∑ a, logHeight₁ (e a) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun a _ => zero_le_logHeight₁ (e a)
  have hsum : ∑ p : Fin N × Fin N,
      ((finrank ℚ L : ℝ) * Real.log 2 + logHeight₁ (e p.1) + logHeight₁ (e p.2)) =
      (N : ℝ) ^ 2 * ((finrank ℚ L : ℝ) * Real.log 2) + N * S + N * S := by
    simp only [Fintype.sum_prod_type, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, hS,
      Finset.mul_sum]
    ring
  have left_kernel_of_one_minus_eps : sum_of_heights_height_bounds_special_sets e * finrank ℚ L = S := by
    rw [sum_of_heights_height_bounds_special_sets, Finset.sum_mul, hS]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ht, div_mul_cancel₀ _ hD.ne']
  have log_bound : ∑ᶠ (v : HeightOneSpectrum (𝓞 L)) (_ : ¬ unit_valuation_at_e e v),
      Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
      2 * ((N : ℝ) ^ 2 * ((finrank ℚ L : ℝ) * Real.log 2) + N * S + N * S) := by
    refine hcov.trans ?_
    rw [← hsum, Finset.mul_sum]
    exact Finset.sum_le_sum fun p _ =>
      (sum_log_abs_norm_le_two_log_height (hg0 p)).trans (by linarith [hgp p])
  rw [bad_height_sum, div_le_iff₀ hD]
  have v_le_bound_expr : ((4 * N + 2) * sum_of_heights_height_bounds_special_sets e + 2 * N ^ 2) * (finrank ℚ L : ℝ) =
      (4 * N + 2) * S + 2 * N ^ 2 * finrank ℚ L := by
    rw [← left_kernel_of_one_minus_eps]
    ring
  have nonvanishing_log_representation : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  have imaginary_part_lower : (N : ℝ) ^ 2 * ((finrank ℚ L : ℝ) * Real.log 2) ≤ N ^ 2 * finrank ℚ L := by
    rw [← mul_assoc]
    exact mul_le_of_le_one_right (by positivity) nonvanishing_log_representation
  rw [v_le_bound_expr]
  nlinarith [mul_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) hS0]

end valuation_height_bounds_3.quadratic_field_height_bounds
