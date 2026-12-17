import Proofs.weighted_normal_form

open MvPolynomial Finsupp
noncomputable section
namespace bounded_height_framework_2.weighted_degree_support

section Graded

variable (K : Type) {O : Type} [Field K] [CommRing O] [Algebra K O]

private def monomial_linear_map (k : ℕ) : O →ₗ[K] Polynomial O :=
  (Polynomial.monomial k).restrictScalars K

private lemma monomial_linear_map_eval (k : ℕ) (u : O) :
    monomial_linear_map K k u = Polynomial.monomial k u := rfl

variable {K}

private lemma monomial_map_multiplicative (a b : ℕ) (x y : O) :
    monomial_linear_map K (a + b) (x * y) = monomial_linear_map K a x * monomial_linear_map K b y := by
  simp [monomial_linear_map_eval, Polynomial.monomial_mul_monomial]

private lemma monomial_map_submodule_product (a b : ℕ) (P Q : Submodule K O) :
    (P * Q).map (monomial_linear_map K (a + b)) = P.map (monomial_linear_map K a) * Q.map (monomial_linear_map K b) := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap, Submodule.mul_le]
    intro x hx y hy
    rw [Submodule.mem_comap, monomial_map_multiplicative]
    exact Submodule.mul_mem_mul (Submodule.mem_map_of_mem hx) (Submodule.mem_map_of_mem hy)
  · rw [Submodule.mul_le]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [← monomial_map_multiplicative]
    exact Submodule.mem_map_of_mem (Submodule.mul_mem_mul hx hy)

private lemma monomial_map_power_identity (U : Submodule K O) (k : ℕ) :
    U.map (monomial_linear_map K 1) ^ k = (U ^ k).map (monomial_linear_map K k) := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, Submodule.one_eq_span, Submodule.one_eq_span, Submodule.map_span,
      Set.image_singleton]
    simp [monomial_linear_map_eval]
  | succ k ih => rw [pow_succ, pow_succ, ih, monomial_map_submodule_product]

private lemma monomial_map_coefficient_vanishing (U : Submodule K O) (s : ℕ) {z : Polynomial O}
    (hz : z ∈ ⨆ j ≤ s, U.map (monomial_linear_map K 1) ^ j) : z.coeff (s + 1) = 0 := by
  have hle : (⨆ j ≤ s, U.map (monomial_linear_map K 1) ^ j) ≤
      LinearMap.ker ((Polynomial.lcoeff O (s + 1)).restrictScalars K) := by
    refine iSup₂_le fun j hj => ?_
    rw [monomial_map_power_identity, Submodule.map_le_iff_le_comap]
    intro x _
    simp only [Submodule.mem_comap, LinearMap.mem_ker, LinearMap.restrictScalars_apply,
      Polynomial.lcoeff_apply, monomial_linear_map_eval, Polynomial.coeff_monomial]
    simp [show j ≠ s + 1 by omega]
  simpa using hle hz

end Graded

theorem main_theorem_22 : main_implication_chain_three_sieve_bilinear_intersection_axioms := by
  intro hP hN σ K _ _ _ J
  classical
  obtain ⟨S, hS⟩ := (IsNoetherian.noetherian J : J.FG)
  let U : Submodule K (MvPolynomial σ K) := Submodule.span K (S : Set (MvPolynomial σ K))
  let V : Submodule K (Polynomial (MvPolynomial σ K)) := U.map (monomial_linear_map K 1)
  have h_fg_3 : V.FG := (Submodule.fg_span S.finite_toSet).map _
  obtain ⟨V', s, h_v'_property, h_house_bound_13, -, house_pow_le_pow_house⟩ := hN K K (Polynomial (MvPolynomial σ K))
    (Polynomial (MvPolynomial σ K)) (Fintype.card σ + 1) V 0 (hP K σ) h_fg_3 (by rw [Submodule.map_zero]; simp)
  simp only [Submodule.span_eq] at house_pow_le_pow_house
  have hinj : Function.Injective (monomial_linear_map K 1 : MvPolynomial σ K → Polynomial (MvPolynomial σ K)) :=
    Polynomial.monomial_injective 1
  set U' := V'.comap (monomial_linear_map K 1)
  have map_monomial_eq_v : U'.map (monomial_linear_map K 1) = V' :=
    Submodule.map_comap_eq_of_le (h_v'_property.trans (LinearMap.map_le_range (f := monomial_linear_map K 1)))
  have h_matrix_product_one : U' ≤ U := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := h_v'_property (Submodule.mem_comap.mp hx)
    rwa [← hinj hyx]
  have hrank : Module.finrank K U' ≤ Fintype.card σ + 1 := by
    rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj U'), map_monomial_eq_v]
    exact h_house_bound_13
  have key : U ^ (s + 1) ≤ U' * U ^ s := by
    intro u hu
    have h1 : monomial_linear_map K (s + 1) u ∈ V ^ (s + 1) := by
      rw [monomial_map_power_identity]; exact Submodule.mem_map_of_mem hu
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp (house_pow_le_pow_house h1)
    rw [← map_monomial_eq_v, monomial_map_power_identity, ← monomial_map_submodule_product] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    have norm_nonneg_z := monomial_map_coefficient_vanishing U s hz
    have hc : w = u := by
      have := congrArg (fun q : Polynomial (MvPolynomial σ K) => q.coeff (s + 1)) hyz
      simpa [monomial_linear_map_eval, Polynomial.coeff_monomial, norm_nonneg_z, add_comm 1 s] using this
    rw [← hc]
    exact hw
  have tower_growth_result : ∀ j, U ^ (s + j) ≤ U' ^ j * U ^ s := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      calc U ^ (s + (j + 1)) = U ^ (s + j) * U := by rw [← add_assoc, pow_succ]
        _ ≤ U' ^ j * U ^ s * U := mul_le_mul' ih le_rfl
        _ = U' ^ j * U ^ (s + 1) := by rw [mul_assoc, pow_succ]
        _ ≤ U' ^ j * (U' * U ^ s) := mul_le_mul' le_rfl key
        _ = U' ^ (j + 1) * U ^ s := by rw [pow_succ, mul_assoc]
  have : FiniteDimensional K U := FiniteDimensional.span_finset K S
  have : FiniteDimensional K U' := Submodule.finiteDimensional_of_le h_matrix_product_one
  let b := Module.finBasis K U'
  let g : Fin (Fintype.card σ + 1) → MvPolynomial σ K := fun i =>
    if h : (i : ℕ) < Module.finrank K U' then (b ⟨i, h⟩ : MvPolynomial σ K) else 0
  have hg : ∀ i, g i ∈ U' := by
    intro i
    simp only [g]
    split_ifs
    · exact (b _).2
    · exact zero_mem _
  set I := Ideal.span (Set.range g)
  have restrict_scalars_2 : U' ≤ I.restrictScalars K := by
    intro x hx
    have hx' : x = ∑ i, b.repr ⟨x, hx⟩ i • (b i : MvPolynomial σ K) := by
      have := congrArg U'.subtype (b.sum_repr ⟨x, hx⟩)
      rw [map_sum] at this
      simpa using this.symm
    rw [hx']
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    refine Ideal.subset_span ⟨⟨i, lt_of_lt_of_le i.2 hrank⟩, ?_⟩
    simp [g, i.2]
  have h_restrict_le_2 : ∀ j, U' ^ j ≤ (I ^ j).restrictScalars K := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, pow_succ]
      exact Submodule.mul_le.mpr fun x hx y hy => Ideal.mul_mem_mul (ih hx) (restrict_scalars_2 hy)
  have fractal_witness : U ≤ J.restrictScalars K :=
    Submodule.span_le.mpr fun x hx => hS ▸ Ideal.subset_span hx
  have h_encard_le : J ≤ Ideal.span (↑U : Set (MvPolynomial σ K)) := by
    rw [← hS]
    exact Ideal.span_mono (Submodule.subset_span : (S : Set (MvPolynomial σ K)) ⊆ U)
  have h_pow_le_j_2 : ∀ n, J ^ n ≤ Ideal.span (↑(U ^ n) : Set (MvPolynomial σ K)) := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
      exact Ideal.subset_span (Submodule.one_le.mp le_rfl)
    | succ n ih =>
      rw [pow_succ]
      refine (Ideal.mul_mono ih h_encard_le).trans ?_
      rw [Ideal.span_mul_span, pow_succ]
      exact Ideal.span_mono (Submodule.mul_subset_mul _ _)
  refine ⟨g, s, fun i => fractal_witness (h_matrix_product_one (hg i)), fun j => (h_pow_le_j_2 (s + j)).trans (Ideal.span_le.mpr ?_)⟩
  intro x hx
  have hfin : U' ^ j * U ^ s ≤ (I ^ j).restrictScalars K :=
    Submodule.mul_le.mpr fun y hy z _ => Ideal.mul_mem_right z _ (h_restrict_le_2 j hy)
  exact hfin (tower_growth_result j hx)

end bounded_height_framework_2.weighted_degree_support
