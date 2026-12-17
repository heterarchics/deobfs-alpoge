import Proofs.discriminant_conductor_bound

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.adelic_structure

open NumberField Height Module Polynomial

namespace place_multiplicity_product_formula

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

omit [NumberField F] [NumberField E] in
theorem lies_over_iff_comap_eq (v : InfinitePlace F) (w : InfinitePlace E) :
    w.LiesOver v ↔ w.comap (algebraMap F E) = v := by
  constructor
  · intro h
    exact InfinitePlace.LiesOver.comap_eq w v
  · intro h
    subst h
    exact ⟨rfl⟩

open scoped Classical in
theorem sum_multiplicities_places_over (v : InfinitePlace F) :
    ∑ w ∈ (v.placesOver E).toFinset, w.mult = finrank F E * v.mult := by
  rw [← InfinitePlace.sum_inertiaDeg_eq_finrank F E v, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hw' : w ∈ InfinitePlace.placesOver E v := Set.mem_toFinset.mp hw
  have : w.LiesOver v := hw'
  rw [InfinitePlace.inertiaDeg_eq_finrank v w, ← InfinitePlace.mult_mul_finrank (v := v) w,
    mul_comm]

open scoped Classical in
theorem product_formula_infinite_places_place_multiplicity_product_formula {ι : Type} (x : ι → F) :
    ∏ w : InfinitePlace E, (⨆ i, w (algebraMap F E (x i))) ^ w.mult =
      (∏ v : InfinitePlace F, (⨆ i, v (x i)) ^ v.mult) ^ finrank F E := by
  rw [← Finset.prod_fiberwise Finset.univ (fun w : InfinitePlace E => w.comap (algebraMap F E)),
    ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun v _ => ?_
  have h1 : ∀ w ∈ Finset.univ.filter (fun w : InfinitePlace E => w.comap (algebraMap F E) = v),
      (⨆ i, w (algebraMap F E (x i))) ^ w.mult = (⨆ i, v (x i)) ^ w.mult := by
    intro w hw
    have hw' : w.comap (algebraMap F E) = v := (Finset.mem_filter.mp hw).2
    congr 1
    exact iSup_congr fun i => InfinitePlace.comp_of_comap_eq hw' (x i)
  have h2 : Finset.univ.filter (fun w : InfinitePlace E => w.comap (algebraMap F E) = v) =
      (v.placesOver E).toFinset := by
    ext w
    rw [Finset.mem_filter, Set.mem_toFinset]
    simp only [Finset.mem_univ, true_and]
    exact (lies_over_iff_comap_eq v w).symm
  rw [Finset.prod_congr rfl h1, Finset.prod_pow_eq_pow_sum, ← pow_mul, h2,
    sum_multiplicities_places_over, mul_comm]

theorem product_formula_finite_places_place_multiplicity_product_formula {ι : Type} [Finite ι] (y : ι → 𝓞 F) (hy : y ≠ 0) :
    ∏ᶠ w : FinitePlace E, ⨆ i, w (algebraMap F E (y i)) =
      (∏ᶠ v : FinitePlace F, ⨆ i, v (y i)) ^ finrank F E := by
  set im_norm_product_bound : ι → 𝓞 E := fun i => algebraMap (𝓞 F) (𝓞 E) (y i) with h_y_witness
  have h_norm_product_ne_zero : im_norm_product_bound ≠ 0 := by
    intro h
    apply hy
    funext i
    have := congrFun h i
    simp only [h_y_witness, Pi.zero_apply] at this
    exact (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 E)) (by simpa using this)
  have hcoe : ∀ i, algebraMap F E (y i) = ((im_norm_product_bound i : 𝓞 E) : E) := by
    intro i
    simp [h_y_witness, ← IsScalarTower.algebraMap_apply]
  have hF := NumberField.absNorm_mul_finprod_finitePlace_eq_one hy
  have hE := NumberField.absNorm_mul_finprod_finitePlace_eq_one h_norm_product_ne_zero
  have hI : Ideal.span (Set.range im_norm_product_bound) =
      (Ideal.span (Set.range y)).map (algebraMap (𝓞 F) (𝓞 E)) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  rw [hI, Ideal.absNorm_algebraMap, Nat.cast_pow] at hE
  simp_rw [hcoe]
  set a : ℝ := ((Ideal.span (Set.range y)).absNorm : ℝ)
  set P := ∏ᶠ v : FinitePlace F, ⨆ i, v (y i)
  set Q := ∏ᶠ w : FinitePlace E, ⨆ i, w ((im_norm_product_bound i : 𝓞 E) : E)
  have hd : finrank (𝓞 F) (𝓞 E) = finrank F E := 
    (IsFractionRing.finrank_eq (𝓞 F) F (𝓞 E) E).symm
  rw [hd] at hE
  calc Q = Q * (a * P) ^ finrank F E := by rw [hF, one_pow, mul_one]
    _ = (a ^ finrank F E * Q) * P ^ finrank F E := by ring
    _ = P ^ finrank F E := by rw [hE, one_mul]

end place_multiplicity_product_formula

theorem place_multiplicity_product_formula : log_height_multiplicativity_conjecture_discriminant_height_main_2 := by
  intro F E ι _ _ _ _ _ _ x
  by_cases hx : x = 0
  · subst hx
    have h0 : (algebraMap F E ∘ (0 : ι → F)) = 0 := by
      funext i
      simp
    rw [h0, logHeight_zero, logHeight_zero, mul_zero]
  obtain ⟨⟨b, hb⟩, hbx⟩ :=
    IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 F)) x
  choose y hy using hbx
  set c : F := algebraMap (𝓞 F) F b with hc
  have hc0 : c ≠ 0 := by
    rw [hc]
    exact (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb)
  have hcx : c • x = fun i => ((y i : 𝓞 F) : F) := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, hc, ← Algebra.smul_def]
    exact (hy i).symm
  have hy0 : y ≠ 0 := by
    intro h
    apply hx
    funext i
    have := congrFun hcx i
    simp only [h, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at this
    simpa [hc0] using this
  have hxE : algebraMap F E ∘ (c • x) = algebraMap F E c • (algebraMap F E ∘ x) := by
    funext i
    simp
  have h_e_eq_zero : algebraMap F E c ≠ 0 := by simpa using hc0
  have key : mulHeight (algebraMap F E ∘ (c • x)) = mulHeight (c • x) ^ finrank F E := by
    have norm_nonneg_z : (c • x) ≠ 0 := by
      intro h
      exact hx (by simpa [hc0] using h)
    have h_scaled_nonzero : algebraMap F E ∘ (c • x) ≠ 0 := by
      intro h
      apply norm_nonneg_z
      funext i
      have := congrFun h i
      simpa using this
    rw [NumberField.mulHeight_eq h_scaled_nonzero, NumberField.mulHeight_eq norm_nonneg_z, mul_pow]
    congr 1
    · exact place_multiplicity_product_formula.product_formula_infinite_places_place_multiplicity_product_formula (E := E) (c • x)
    · rw [hcx]
      exact place_multiplicity_product_formula.product_formula_finite_places_place_multiplicity_product_formula (E := E) y hy0
  rw [hxE, mulHeight_smul_eq_mulHeight _ h_e_eq_zero, mulHeight_smul_eq_mulHeight _ hc0] at key
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, key, Real.log_pow]

end bounded_height_framework.height_bound_conjectures_2.adelic_structure
