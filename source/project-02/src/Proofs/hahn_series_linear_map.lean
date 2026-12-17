import Proofs.hypothesis_implication_chain_2

noncomputable section

open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.zeta_function_structure.hahn_series_linear_maps

open bounded_height_framework.height_bound_conjectures_2 bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system

private theorem hahn_series_neg_coeff_support_finite {R : Type} [CommRing R] (p : ℕ → R) (y : R⸨X⸩) :
    (Function.support fun l : ℕ => y.coeff (-(l : ℤ)) * p l).Finite := by
  refine (Set.finite_Iic (-y.order).toNat).subset fun l hl => ?_
  have hc : y.coeff (-(l : ℤ)) ≠ 0 := left_ne_zero_of_mul hl
  have ho := HahnSeries.order_le_of_coeff_ne_zero hc
  simp only [Set.mem_Iic]
  omega

private theorem eval_neg_add {R : Type} [CommRing R] (p : ℕ → R) (y z : R⸨X⸩) :
    gen_element_of_index_schanuel_main_existence p (y + z) = gen_element_of_index_schanuel_main_existence p y + gen_element_of_index_schanuel_main_existence p z := by
  unfold gen_element_of_index_schanuel_main_existence
  simp only [HahnSeries.coeff_add, add_mul]
  exact finsum_add_distrib (hahn_series_neg_coeff_support_finite p y) (hahn_series_neg_coeff_support_finite p z)

private theorem eval_neg_smul {R : Type} [CommRing R] (p : ℕ → R) (c : R) (y : R⸨X⸩) :
    gen_element_of_index_schanuel_main_existence p (c • y) = c * gen_element_of_index_schanuel_main_existence p y := by
  unfold gen_element_of_index_schanuel_main_existence
  rw [mul_finsum' _ _ (hahn_series_neg_coeff_support_finite p y)]
  simp only [HahnSeries.coeff_smul, smul_eq_mul, mul_assoc]

private theorem eval_neg_coeff_zero {R : Type} [CommRing R] (p : ℕ → R) : gen_element_of_index_schanuel_main_existence p 0 = 0 := by
  simp [gen_element_of_index_schanuel_main_existence]

private theorem order_and_leading_coeff_characterization {R : Type} [CommRing R] {z : R⸨X⸩} {n : ℤ}
    (h0 : ∀ m < n, z.coeff m = 0) (hn : z.coeff n ≠ 0) : z.order = n ∧ z.leadingCoeff = z.coeff n := by
  have hz : z ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hn
  have independent_on_Z : n ≤ z.order := by
    by_contra h
    have hlc : z.leadingCoeff ≠ 0 := HahnSeries.leadingCoeff_eq_zero.not.2 hz
    rw [HahnSeries.leadingCoeff_eq] at hlc
    exact hlc (h0 _ (lt_of_not_ge h))
  have heq : z.order = n := le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hn) independent_on_Z
  exact ⟨heq, by rw [HahnSeries.leadingCoeff_eq, heq]⟩

private def hahn_series_map_ring_hom_hahn_series_linear_maps (F E : Type) [Field F] [Field E] [Algebra F E] : F⸨X⸩ →+* E⸨X⸩ where
  toFun y := y.map (algebraMap F E)
  map_one' := by ext n; simp [HahnSeries.coeff_one, apply_ite]
  map_mul' x y := HahnSeries.map_mul (algebraMap F E).toNonUnitalRingHom
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

private theorem hahn_series_map_coeff_hahn_series_linear_maps {F E : Type} [Field F] [Field E] [Algebra F E] (y : F⸨X⸩) (n : ℤ) :
    (hahn_series_map_ring_hom_hahn_series_linear_maps F E y).coeff n = algebraMap F E (y.coeff n) := rfl

private theorem algebra_map_hahn_series_single_hahn_series_linear_maps {F E : Type} [Field F] [Field E] [Algebra F E] (a : F) :
    algebraMap F E⸨X⸩ a = HahnSeries.single 0 (algebraMap F E a) := by
  rw [HahnSeries.algebraMap_apply']
  simp [PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]

private theorem algebra_map_hahn_series_via_base {F E : Type} [Field F] [Field E] [Algebra F E] (a : F) :
    hahn_series_map_ring_hom_hahn_series_linear_maps F E (algebraMap F F⸨X⸩ a) = algebraMap F E⸨X⸩ a := by
  ext n
  rw [hahn_series_map_coeff_hahn_series_linear_maps, integral_covering_and_lifting.hahn_algebra_map_single_zero, algebra_map_hahn_series_single_hahn_series_linear_maps]
  by_cases h : n = 0 <;> simp [h]

private theorem algebra_map_hahn_series_commutes {F E : Type} [Field F] [Field E] [Algebra F E] (a : F) :
    algebraMap F E⸨X⸩ a = algebraMap E E⸨X⸩ (algebraMap F E a) := by
  rw [algebra_map_hahn_series_single_hahn_series_linear_maps, integral_covering_and_lifting.hahn_algebra_map_single_zero]

theorem main_approximation_existence_hahn_series_linear_maps (main_hypothesis_bundle_assembled : core_hypotheses_bundle) (embedding_structure_valuation_independence_properties : embedding_structure_sieve_bilinear_intersection_axioms) {F E : Type} [Field F] [Field E]
    [Algebra F E] {g n : ℕ} {A : Subalgebra F F⸨X⸩} (χ : Fin n → A →ₐ[F] F) (C : step_function_structure_matrix_step_filtration_foundations F g)
    (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩) (hC : C.good_hypotheses) (hΦ : graded_automorphism 1 Φ) (hCA : A.map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) = C.ring)
    (p : Fin n → ℕ → F) (hp : ∀ i, is_cone_point C (p i)) (h_chi_eval : ∀ i (a : A), χ i a = gen_element_of_index_schanuel_main_existence (p i) (Φ a))
    (D : extended_curve_data E g n) (Ψ : E⸨X⸩ ≃ₐ[E] E⸨X⸩) (μ : E) (v : AbsoluteValue E ℝ) (hD : D.good_hypotheses)
    (hiso : ((⟨C, p⟩ : extended_curve_data F g n).map (algebraMap F E)).matroid_isomorphism D 1 Ψ) (hμ : μ ≠ 0)
    (hb : ∀ j ∈ Set.Icc (2 * g) (4 * g), (∀ w : ℕ, v (μ ^ w * D.c j w) ≤ 1) ∧ ∀ i, v (μ ^ j * D.val i j) ≤ 1) :
    ∃ ι : A →ₐ[F] E⸨X⸩, approximation_property_height_bound_conjectures_3 g χ v ι μ := by
  have hS := main_hypothesis_bundle_assembled.cells.height_with_iff
  have hΨ : (C.map (algebraMap F E)).matroid_isomorphism D.tostep_function_structure_matrix_step_filtration_foundations 1 Ψ := hiso.1
  set mu_unit : Eˣ := Units.mk0 μ hμ with h_measure_univ_ne_zero
  have h_val_lt_one_13 : ∀ n : ℤ, ((mu_unit ^ n : Eˣ) : E) = μ ^ n := fun n => by
    rw [Units.val_zpow_eq_zpow_val, h_measure_univ_ne_zero, Units.val_mk0]
  obtain ⟨σ, hσ, h_derivation_in⟩ := ((hS.jacobian_groupoid_props E).2 mu_unit).1
  let ρ : A →+* E⸨X⸩ := (hahn_series_map_ring_hom_hahn_series_linear_maps F E).comp (Φ.toRingHom.comp A.val.toRingHom)
  let ι : A →ₐ[F] E⸨X⸩ :=
    { toRingHom := (σ.toRingHom.comp Ψ.toRingHom).comp ρ
      commutes' := fun a => by
        change σ (Ψ (hahn_series_map_ring_hom_hahn_series_linear_maps F E (Φ (algebraMap F F⸨X⸩ a)))) = _
        rw [AlgEquiv.commutes, algebra_map_hahn_series_via_base, algebra_map_hahn_series_commutes,
          AlgEquiv.commutes, AlgEquiv.commutes] }
  have hι : ∀ a : A, ι a = σ (Ψ (ρ a)) := fun _ => rfl
  have h_degree_a_map := ((hS.ring_span_char F g C hC).2.2.2.2.2.1 E (algebraMap F E)).1
  have h_mul_ne_zero : ∀ i, is_cone_point (C.map (algebraMap F E)) (algebraMap F E ∘ p i) := fun i =>
    ((embedding_structure_valuation_independence_properties F g C hC).2 (p i) (hp i)).2.2.2.2.1 E (algebraMap F E) |>.1
  have derived_fact : ∀ i (a : A), algebraMap F E (χ i a) = gen_element_of_index_schanuel_main_existence (algebraMap F E ∘ p i) (ρ a) := fun i a => by
    rw [h_chi_eval]
    exact (((embedding_structure_valuation_independence_properties F g C hC).2 (p i) (hp i)).2.2.2.2.1 E (algebraMap F E)).2 (Φ a) |>.symm
  have derivation_comb_zero : ∀ y ∈ Submodule.span E (Set.range ρ), ∃ c : A →₀ E, σ (Ψ y) = (c.sum fun a e => e • ι a) ∧
      ∀ i, (c.sum fun a e => e * algebraMap F E (χ i a)) = gen_element_of_index_schanuel_main_existence (algebraMap F E ∘ p i) y := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, rfl⟩ := hz
      refine ⟨Finsupp.single a 1, ?_, fun i => ?_⟩
      · rw [Finsupp.sum_single_index (by simp), one_smul, hι]
      · rw [Finsupp.sum_single_index (by simp), one_mul, derived_fact]
    | zero =>
      refine ⟨0, by simp, fun i => ?_⟩
      rw [Finsupp.sum_zero_index, eval_neg_coeff_zero]
    | add z z' _ _ hz hz' =>
      obtain ⟨c, hc, hci⟩ := hz
      obtain ⟨c', hc', ci_bound⟩ := hz'
      refine ⟨c + c', ?_, fun i => ?_⟩
      · rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => add_smul _ _ _), map_add, map_add,
          hc, hc']
      · rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => add_mul _ _ _), eval_neg_add, hci, ci_bound]
    | smul e z _ hz =>
      obtain ⟨c, hc, hci⟩ := hz
      refine ⟨e • c, ?_, fun i => ?_⟩
      · rw [Finsupp.sum_smul_index (fun _ => by simp), integral_covering_and_lifting.alg_equiv_smul, integral_covering_and_lifting.alg_equiv_smul, hc,
          Finsupp.smul_sum]
        simp only [mul_smul]
      · rw [Finsupp.sum_smul_index (fun _ => by simp), eval_neg_smul, ← hci, Finsupp.mul_sum]
        simp only [mul_assoc]
  refine ⟨ι, hμ, ?_, ?_⟩
  · intro f
    by_cases hf : f.1 = 0
    · have : f = 0 := Subtype.ext hf
      subst this
      simp
    set n := f.1.order
    have hlc : f.1.coeff n ≠ 0 := by
      have := HahnSeries.leadingCoeff_eq_zero.not.2 hf
      rwa [HahnSeries.leadingCoeff_eq] at this
    have h0 : ∀ m < n, f.1.coeff m = 0 := fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm
    obtain ⟨h1, one_mem_n⟩ := hΦ n f.1 h0
    have h2 : ∀ m < n, (hahn_series_map_ring_hom_hahn_series_linear_maps F E (Φ f.1)).coeff m = 0 := fun m hm => by
      rw [hahn_series_map_coeff_hahn_series_linear_maps, h1 m hm, map_zero]
    obtain ⟨h3, h_arith_eq⟩ := hΨ.1 n _ h2
    obtain ⟨h4, h_odd_integer_exists⟩ := hσ n _ h3
    have complex_sign_to_zmod2 : (ι f).coeff n = μ ^ n * algebraMap F E (f.1.coeff n) := by
      rw [hι]
      change (σ (Ψ (hahn_series_map_ring_hom_hahn_series_linear_maps F E (Φ f.1)))).coeff n = _
      rw [h_odd_integer_exists, h_arith_eq, hahn_series_map_coeff_hahn_series_linear_maps, one_mem_n, h_val_lt_one_13]
      simp
    have kernel_nonzero : (ι f).coeff n ≠ 0 := by
      rw [complex_sign_to_zmod2]
      exact mul_ne_zero (zpow_ne_zero _ hμ) ((map_ne_zero _).2 hlc)
    obtain ⟨ho, hl⟩ := order_and_leading_coeff_characterization (fun m hm => by rw [hι]; exact h4 m hm) kernel_nonzero
    refine ⟨ho, ?_⟩
    rw [hl, complex_sign_to_zmod2, HahnSeries.leadingCoeff_eq]
  · intro k hk
    have h_nat_degree_bound_3 : leading_term_at_k k (D.f k) := (hS.ring_span_char E g D.tostep_function_structure_matrix_step_filtration_foundations hD.1).2.1 k hk.1
    have hmem : D.f k ∈ D.ring := Algebra.subset_adjoin ⟨k, rfl⟩
    rw [← hΨ.2] at hmem
    obtain ⟨y, hy, hyk⟩ := Subalgebra.mem_map.1 hmem
    have hG : Set.range (fun j => (C.f j).map (algebraMap F E)) ⊆ Set.range ρ := by
      rintro _ ⟨j, rfl⟩
      have h_exists_10 : C.f j ∈ C.ring := Algebra.subset_adjoin ⟨j, rfl⟩
      rw [← hCA] at h_exists_10
      obtain ⟨a, ha, h_val_lt_one_3⟩ := Subalgebra.mem_map.1 h_exists_10
      refine ⟨⟨a, ha⟩, ?_⟩
      show hahn_series_map_ring_hom_hahn_series_linear_maps F E (Φ a) = (C.f j).map (algebraMap F E)
      rw [← h_val_lt_one_3]
      rfl
    have h_representable := ((hS.ring_span_char E g _ h_degree_a_map).1 y).1 hy
    have norm_yt_bound : y ∈ Submodule.span E (Set.range ρ) := by
      rw [h_representable]
      by_cases hfin : (Function.support fun l : ℕ =>
          y.coeff (-(l : ℤ)) • (C.map (algebraMap F E)).f l).Finite
      · rw [finsum_eq_sum _ hfin]
        exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span (hG ⟨l, rfl⟩))
      · rw [finsum_of_infinite_support hfin]
        exact Submodule.zero_mem _
    obtain ⟨c, hc, hci⟩ := derivation_comb_zero y norm_yt_bound
    have hcoeff : ∀ n : ℤ, (μ ^ k • σ (D.f k)).coeff n = μ ^ k * (μ ^ n * (D.f k).coeff n) := fun n => by
      rw [HahnSeries.coeff_smul, h_derivation_in, h_val_lt_one_13, smul_eq_mul]
    refine ⟨μ ^ k • c, μ ^ k • σ (D.f k), ?_, ?_⟩
    · have h_y_exists_4 : σ (D.f k) = σ (Ψ y) := by rw [← show Ψ y = D.f k from hyk]
      rw [Finsupp.sum_smul_index (fun _ => by   simp), h_y_exists_4, hc, Finsupp.smul_sum]
      simp only [mul_smul]
    have ideal_restriction_norm_bound : ∀ m < -(k : ℤ), (μ ^ k • σ (D.f k)).coeff m = 0 := fun m hm => by
      rw [hcoeff, h_nat_degree_bound_3.2 m hm, mul_zero, mul_zero]
    have house_one_le_one_house_function_and_theta_polynomials : (μ ^ k • σ (D.f k)).coeff (-(k : ℤ)) = 1 := by
      rw [hcoeff, h_nat_degree_bound_3.1, mul_one, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ hμ)]
    obtain ⟨ho, hl⟩ := order_and_leading_coeff_characterization ideal_restriction_norm_bound (by rw [house_one_le_one_house_function_and_theta_polynomials]; exact one_ne_zero)
    refine ⟨ho, by rw [hl, house_one_le_one_house_function_and_theta_polynomials], fun m => ?_, fun i => ?_⟩
    · by_cases hm : m < -(k : ℤ)
      · rw [ideal_restriction_norm_bound m hm, map_zero]
        exact zero_le_one
      · obtain ⟨w, hw⟩ : ∃ w : ℕ, m = (w : ℤ) - k := ⟨(m + k).toNat, by omega⟩
        have heq : (μ ^ k • σ (D.f k)).coeff m = μ ^ w * D.c k w := by
          rw [hcoeff, ← mul_assoc, step_function_structure_matrix_step_filtration_foundations.c, ← hw, ← zpow_natCast μ k, ← zpow_add₀ hμ, ← zpow_natCast μ w]
          congr 2
          omega
        rw [heq]
        exact (hb k hk).1 w
    · have complex_sign_to_zmod2 : gen_element_of_index_schanuel_main_existence (algebraMap F E ∘ p i) y = D.val i k := by
        rw [((embedding_structure_valuation_independence_properties E g _ h_degree_a_map).2 _ (h_mul_ne_zero i)).2.2.2.2.2 D.tostep_function_structure_matrix_step_filtration_foundations 1 Ψ hD.1 hΨ |>.2 (D.val i) (hD.2 i)
          (hiso.2 i) y hy, show Ψ y = D.f k from hyk]
        exact ((embedding_structure_valuation_independence_properties E g D.tostep_function_structure_matrix_step_filtration_foundations hD.1).2 (D.val i) (hD.2 i)).2.1 k
      rw [Finsupp.sum_smul_index (fun _ => by simp)]
      have hsum : (c.sum fun a e => μ ^ k * e * algebraMap F E (χ i a)) = μ ^ k * D.val i k := by
        rw [← complex_sign_to_zmod2, ← hci, Finsupp.mul_sum]
        simp only [mul_assoc]
      rw [hsum]
      exact (hb k hk).2 i

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.zeta_function_structure.hahn_series_linear_maps
