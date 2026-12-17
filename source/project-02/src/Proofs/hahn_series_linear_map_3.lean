import Proofs.hensel_dvr_implications

noncomputable section

open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.hahn_series_linear_map
open integral_covering_and_lifting integral_covering_and_lifting.coefficient_bundle Function

variable {K : Type} [Field K]

private lemma negative_coeff_support_finite_hahn_series_linear_map (y : K⸨X⸩) : (support fun k : ℕ => y.coeff (-(k : ℤ))).Finite := by
  refine (Finset.range ((-y.order).toNat + 1)).finite_toSet.subset ?_
  intro k hk
  have h := HahnSeries.order_le_of_coeff_ne_zero hk
  simp only [Finset.coe_range, Set.mem_Iio]
  omega

private lemma order_and_leading_coeff_from_coeff {y : K⸨X⸩} {m : ℤ} {a : K} (ha : a ≠ 0) (h1 : y.coeff m = a)
    (h2 : ∀ n < m, y.coeff n = 0) : y.order = m ∧ y.leadingCoeff = a := by
  have hm : y.coeff m ≠ 0 := h1 ▸ ha
  have hy : y ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hm
  have hle := HahnSeries.order_le_of_coeff_ne_zero hm
  have independent_on_Z : m ≤ y.order := by
    by_contra hlt
    exact (HahnSeries.coeff_order_eq_zero.not.mpr hy) (h2 _ (lt_of_not_ge hlt))
  have add_order_eq_n : y.order = m := le_antisymm hle independent_on_Z
  exact ⟨add_order_eq_n, by rw [HahnSeries.leadingCoeff_eq, add_order_eq_n, h1]⟩

private lemma scaled_coeff_support_finite (y : K⸨X⸩) (u : ℕ → K⸨X⸩) :
    (support fun k : ℕ => y.coeff (-(k : ℤ)) • u k).Finite :=
  (negative_coeff_support_finite_hahn_series_linear_map y).subset (support_smul_subset_left (fun k : ℕ => y.coeff (-(k : ℤ))) u)

private def transition_sum_vanishes (u : ℕ → K⸨X⸩) : K⸨X⸩ →ₗ[K] K⸨X⸩ where
  toFun y := ∑ᶠ k : ℕ, y.coeff (-(k : ℤ)) • u k
  map_add' y z := by
    simp only [HahnSeries.coeff_add, add_smul]
    exact finsum_add_distrib (scaled_coeff_support_finite y u) (scaled_coeff_support_finite z u)
  map_smul' c y := by
    simp only [HahnSeries.coeff_smul, smul_eq_mul, mul_smul, RingHom.id_apply]
    exact (smul_finsum' c (scaled_coeff_support_finite y u)).symm

private lemma hahn_series_linear_map_apply (u : ℕ → K⸨X⸩) (y : K⸨X⸩) :
    transition_sum_vanishes u y = ∑ᶠ k : ℕ, y.coeff (-(k : ℤ)) • u k := rfl

private lemma finsum_eq_finset_sum_hahn_series_linear_map {a : ℕ → K} {S : Finset ℕ} (hS : support a ⊆ S) (w : ℕ → K⸨X⸩) :
    ∑ᶠ k, a k • w k = ∑ k ∈ S, a k • w k :=
  finsum_eq_sum_of_support_subset _ ((support_smul_subset_left a w).trans hS)

private lemma linear_map_preserves_product {u w : ℕ → K⸨X⸩} (hmul : ∀ l m, transition_sum_vanishes u (w l * w m) = u l * u m)
    {a b : ℕ → K} {S T : Finset ℕ} (ha : support a ⊆ S) (hb : support b ⊆ T) :
    transition_sum_vanishes u ((∑ᶠ l, a l • w l) * ∑ᶠ m, b m • w m) = (∑ᶠ l, a l • u l) * ∑ᶠ m, b m • u m := by
  rw [finsum_eq_finset_sum_hahn_series_linear_map ha, finsum_eq_finset_sum_hahn_series_linear_map hb, finsum_eq_finset_sum_hahn_series_linear_map ha, finsum_eq_finset_sum_hahn_series_linear_map hb,
    Finset.sum_mul_sum, Finset.sum_mul_sum, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have e : ∀ (c d : K) (p q : K⸨X⸩), c • p * (d • q) = (c * d) • (p * q) := fun c d p q => by
    rw [← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, map_mul]
    ring
  rw [e, e, map_smul, hmul]

private lemma order_of_linear_combination_of_hahn_series {a : ℕ → K} {w : ℕ → K⸨X⸩} {ν : K} (hν : ν ≠ 0) {S cardinality_delta_norm_bounds : Finset ℕ} {m : ℕ}
    (hm : a m ≠ 0) (h_mem_filter_5 : m ∈ S) (filter_eval_clear_denominator : m ∉ cardinality_delta_norm_bounds) (hmax : ∀ k ∈ S, a k ≠ 0 → k ∉ cardinality_delta_norm_bounds → k ≤ m)
    (hw0 : ∀ k ∈ cardinality_delta_norm_bounds, w k = 0)
    (hw : ∀ k ∉ cardinality_delta_norm_bounds, (w k).coeff (-(k : ℤ)) = ν ^ (-(k : ℤ)) ∧ ∀ n < -(k : ℤ), (w k).coeff n = 0) :
    (∑ k ∈ S, a k • w k).order = -(m : ℤ) ∧
      (∑ k ∈ S, a k • w k).leadingCoeff = ν ^ (-(m : ℤ)) * a m := by
  refine order_and_leading_coeff_from_coeff (mul_ne_zero (zpow_ne_zero _ hν) hm) ?_ ?_
  · rw [HahnSeries.coeff_sum, Finset.sum_eq_single m]
    · rw [HahnSeries.coeff_smul, (hw m filter_eval_clear_denominator).1, smul_eq_mul, mul_comm]
    · intro k hk final_assembly_result
      by_cases hak : a k = 0
      · simp [hak]
      by_cases h_k_le_g : k ∈ cardinality_delta_norm_bounds
      · simp [hw0 k h_k_le_g]
      have hlt : k < m := lt_of_le_of_ne (hmax k hk hak h_k_le_g) final_assembly_result
      rw [HahnSeries.coeff_smul, (hw k h_k_le_g).2 _ (by omega), smul_zero]
    · exact fun h => absurd h_mem_filter_5 h
  · intro n hn
    rw [HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun k hk => ?_
    by_cases hak : a k = 0
    · simp [hak]
    by_cases h_k_le_g : k ∈ cardinality_delta_norm_bounds
    · simp [hw0 k h_k_le_g]
    have hle := hmax k hk hak h_k_le_g
    rw [HahnSeries.coeff_smul, (hw k h_k_le_g).2 _ (by omega), smul_zero]

theorem existence_of_unit_and_equiv (cells : pair_with_step_bound) {F E : Type} [Field F] [Field E] [Algebra F E] {g : ℕ}
    {A : Subalgebra F F⸨X⸩} (C : step_function_structure_matrix_step_filtration_foundations F g) (hC : C.good_hypotheses) (hCe : C.global_zeta_properties) (hA : C.ring = A)
    (v : AbsoluteValue E ℝ) (ι : A →ₐ[F] E⸨X⸩) (μ : E) (hι : local_chart_compatibility g v ι μ) :
    ∃ (μ' : Eˣ) (Φ : E⸨X⸩ ≃ₐ[E] E⸨X⸩), (μ' : E) = μ ∧ graded_automorphism μ' Φ ∧
      ∀ f : A, ι f = Φ (f.1.map (algebraMap F E)) := by
  subst hA
  obtain ⟨hμ, add_order_eq_n, -⟩ := hι
  have hmem : ∀ k, C.f k ∈ C.ring := fun k => Algebra.subset_adjoin ⟨k, rfl⟩
  set u : ℕ → E⸨X⸩ := fun k => ι ⟨C.f k, hmem k⟩ with hu
  have basis := cells.height_with_iff.ring_span_char
  obtain ⟨h_basis_2, -, -, h_basis_component, -⟩ := (basis F g C hC).2.2.2.2.2.1 E (algebraMap F E)
  set extend_graph_with_multiplicities := C.map (algebraMap F E) with hCE
  have aeval_scaling_homogeneous_norm_and_integral_dependence : ∀ (c : F) (a : C.ring), ι (c • a) = algebraMap F E c • ι a := fun c a => by
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
      HahnSeries.ofPowerSeries_C, HahnSeries.C_mul_eq_smul]
  have exp_nilpotent_intertiner : ∀ y (hy : y ∈ C.ring), transition_sum_vanishes u (y.map (algebraMap F E)) = ι ⟨y, hy⟩ := fun y hy => by
    have hb := ((basis F g C hC).1 y).1 hy
    have hS := negative_coeff_support_finite_hahn_series_linear_map y
    have hy' : (⟨y, hy⟩ : C.ring) = ∑ k ∈ hS.toFinset, y.coeff (-(k : ℤ)) • ⟨C.f k, hmem k⟩ := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum]
      simp only [SetLike.val_smul]
      conv_lhs => rw [hb]
      rw [finsum_eq_sum_of_support_subset _ (s := hS.toFinset) (fun k hk => by
        simp only [Set.Finite.coe_toFinset, mem_support] at hk ⊢
        intro h0
        exact hk (by rw [h0, zero_smul]))]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Algebra.smul_def, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
        RingHom.id_apply, HahnSeries.ofPowerSeries_C, HahnSeries.C_mul_eq_smul]
    rw [hahn_series_linear_map_apply, hy', map_sum, finsum_eq_finset_sum_hahn_series_linear_map (S := hS.toFinset)]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [aeval_scaling_homogeneous_norm_and_integral_dependence]
      rfl
    · intro k hk
      simp only [mem_support, HahnSeries.map_coeff, ne_eq, map_eq_zero] at hk
      simpa using hk
  have forall_pq_poly : ∀ p q : F⸨X⸩,
      (p * q).map (algebraMap F E) = p.map (algebraMap F E) * q.map (algebraMap F E) :=
    fun p q => HahnSeries.map_mul ((algebraMap F E : F →+* E) : F →ₙ+* E)
  have h_map_one : (1 : F⸨X⸩).map (algebraMap F E) = 1 := by
    ext n
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_one]
    split_ifs <;> simp
  have hgen : ∀ l m, transition_sum_vanishes u (extend_graph_with_multiplicities.f l * extend_graph_with_multiplicities.f m) = u l * u m := fun l m => by
    rw [hCE]
    change transition_sum_vanishes u ((C.f l).map _ * (C.f m).map _) = _
    rw [← forall_pq_poly, exp_nilpotent_intertiner _ (C.ring.mul_mem (hmem l) (hmem m)), ← map_mul]
    rfl
  have house_one_le_one_house_function_and_theta_polynomials : transition_sum_vanishes u 1 = 1 := by
    conv_lhs => rw [← h_map_one]
    rw [exp_nilpotent_intertiner _ C.ring.one_mem]
    exact map_one ι
  have hmul : ∀ x y : extend_graph_with_multiplicities.ring, transition_sum_vanishes u (x.1 * y.1) = transition_sum_vanishes u x.1 * transition_sum_vanishes u y.1 := by
    intro x y
    have hx := ((basis E g extend_graph_with_multiplicities h_basis_2).1 x.1).1 x.2
    have hy := ((basis E g extend_graph_with_multiplicities h_basis_2).1 y.1).1 y.2
    conv_lhs => rw [hx, hy]
    exact linear_map_preserves_product hgen (by rw [Set.Finite.coe_toFinset (negative_coeff_support_finite_hahn_series_linear_map x.1)])
      (by rw [Set.Finite.coe_toFinset (negative_coeff_support_finite_hahn_series_linear_map y.1)])
  let even_embedding : extend_graph_with_multiplicities.ring →ₐ[E] E⸨X⸩ :=
    { toFun := fun f => transition_sum_vanishes u f.1
      map_one' := house_one_le_one_house_function_and_theta_polynomials
      map_mul' := hmul
      map_zero' := map_zero (transition_sum_vanishes u)
      map_add' := fun x y => map_add (transition_sum_vanishes u) x.1 y.1
      commutes' := fun r => by
        change transition_sum_vanishes u (algebraMap E E⸨X⸩ r) = algebraMap E E⸨X⸩ r
        have hr : algebraMap E E⸨X⸩ r = r • (1 : E⸨X⸩) := by
          rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
            RingHom.id_apply, HahnSeries.ofPowerSeries_C, ← HahnSeries.C_mul_eq_smul, mul_one]
        rw [hr, map_smul, house_one_le_one_house_function_and_theta_polynomials] }
  have h_geodesic_bound : ∀ f : extend_graph_with_multiplicities.ring, even_embedding f = transition_sum_vanishes u f.1 := fun f => rfl
  have extend_zero_x : ∀ k ∈ C.cardinality_delta_norm_bounds, extend_graph_with_multiplicities.f k = 0 := fun k hk => by
    rw [hCE]
    change (C.f k).map _ = 0
    rw [hC.zero k hk]
    ext n
    simp
  have finrank_pos_6 : ∀ k ∉ C.cardinality_delta_norm_bounds, (C.f k).order = -(k : ℤ) ∧ (C.f k).leadingCoeff = 1 := fun k hk =>
    order_and_leading_coeff_from_coeff one_ne_zero (by simpa using hC.valuation_subring_span_decomposition k hk k hk) fun n hn => by
      have := hCe k (n + k) (by omega)
      simpa [step_function_structure_matrix_step_filtration_foundations.c] using this
  have h_coeff_identity : ∀ k ∉ C.cardinality_delta_norm_bounds, (extend_graph_with_multiplicities.f k).coeff (-(k : ℤ)) = (1 : E) ^ (-(k : ℤ)) ∧
      ∀ n < -(k : ℤ), (extend_graph_with_multiplicities.f k).coeff n = 0 := fun k hk => by
    rw [hCE]
    refine ⟨?_, fun n hn => ?_⟩
    · change ((C.f k).map _).coeff _ = _
      have h := HahnSeries.leadingCoeff_eq (x := C.f k)
      rw [(finrank_pos_6 k hk).1, (finrank_pos_6 k hk).2] at h
      rw [HahnSeries.map_coeff, ← h]
      simp
    · change ((C.f k).map _).coeff _ = _
      rw [HahnSeries.map_coeff, HahnSeries.coeff_eq_zero_of_lt_order (by rw [(finrank_pos_6 k hk).1]; exact hn), map_zero]
  have hu0 : ∀ k ∈ C.cardinality_delta_norm_bounds, u k = 0 := fun k hk => by
    have h0 : (⟨C.f k, hmem k⟩ : C.ring) = 0 := Subtype.ext (hC.zero k hk)
    simp only [u, h0, map_zero]
  have hwu : ∀ k ∉ C.cardinality_delta_norm_bounds, (u k).coeff (-(k : ℤ)) = μ ^ (-(k : ℤ)) ∧ ∀ n < -(k : ℤ), (u k).coeff n = 0 :=
    fun k hk => by
      obtain ⟨ho, hl⟩ := add_order_eq_n ⟨C.f k, hmem k⟩
      simp only [(finrank_pos_6 k hk).1, (finrank_pos_6 k hk).2, map_one, mul_one] at ho hl
      refine ⟨?_, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by rw [ho]; exact hn)⟩
      change (ι ⟨C.f k, hmem k⟩).coeff _ = _
      have h := HahnSeries.leadingCoeff_eq (x := ι ⟨C.f k, hmem k⟩)
      rw [ho] at h
      rw [← h, hl]
  have analyticity_hyp : ∀ f : extend_graph_with_multiplicities.ring, (even_embedding f).order = f.1.order ∧
      (even_embedding f).leadingCoeff = ((Units.mk0 μ hμ : Eˣ) : E) ^ f.1.order * f.1.leadingCoeff := by
    intro f
    rw [h_geodesic_bound, Units.val_mk0]
    by_cases rational_in_zmultiples_implies_zero : f.1 = 0
    · rw [rational_in_zmultiples_implies_zero, map_zero]
      simp
    set S := (negative_coeff_support_finite_hahn_series_linear_map f.1).toFinset
    have h_ball_sphere_product : support (fun k : ℕ => f.1.coeff (-(k : ℤ))) ⊆ S := by rw [Set.Finite.coe_toFinset]
    have hfE : f.1 = ∑ k ∈ S, f.1.coeff (-(k : ℤ)) • extend_graph_with_multiplicities.f k := by
      rw [← finsum_eq_finset_sum_hahn_series_linear_map h_ball_sphere_product]
      exact ((basis E g extend_graph_with_multiplicities h_basis_2).1 f.1).1 f.2
    have h_coeff_eq : transition_sum_vanishes u f.1 = ∑ k ∈ S, f.1.coeff (-(k : ℤ)) • u k := by
      rw [hahn_series_linear_map_apply, finsum_eq_finset_sum_hahn_series_linear_map h_ball_sphere_product]
    set T := S.filter fun k => k ∉ C.cardinality_delta_norm_bounds
    have hT : T.Nonempty := by
      by_contra hT
      apply rational_in_zmultiples_implies_zero
      rw [hfE]
      refine Finset.sum_eq_zero fun k hk => ?_
      by_cases h_k_le_g : k ∈ C.cardinality_delta_norm_bounds
      · rw [extend_zero_x k h_k_le_g, smul_zero]
      · exact absurd ⟨k, Finset.mem_filter.mpr ⟨hk, h_k_le_g⟩⟩ hT
    have h_applied_14 := Finset.mem_filter.mp (T.max'_mem hT)
    have hm : f.1.coeff (-((T.max' hT : ℕ) : ℤ)) ≠ 0 := by
      have h := h_applied_14.1
      rwa [Set.Finite.mem_toFinset] at h
    have hmax : ∀ k ∈ S, f.1.coeff (-(k : ℤ)) ≠ 0 → k ∉ C.cardinality_delta_norm_bounds → k ≤ T.max' hT := fun k hk _ h_k_le_g =>
      T.le_max' k (Finset.mem_filter.mpr ⟨hk, h_k_le_g⟩)
    obtain ⟨h1, h2⟩ := order_of_linear_combination_of_hahn_series one_ne_zero hm h_applied_14.1 h_applied_14.2 hmax extend_zero_x h_coeff_identity
    obtain ⟨h3, h4⟩ := order_of_linear_combination_of_hahn_series hμ hm h_applied_14.1 h_applied_14.2 hmax hu0 hwu
    rw [← hfE] at h1 h2
    rw [h_coeff_eq, h3, h4, h1, h2]
    simp
  obtain ⟨Φ, hΦ, h_equiv_2⟩ := (cells.automorphism_ext_field E g extend_graph_with_multiplicities (Units.mk0 μ hμ) h_basis_2).2.2 even_embedding analyticity_hyp
  refine ⟨Units.mk0 μ hμ, Φ, rfl, hΦ, fun f => ?_⟩
  have h := h_equiv_2 ⟨f.1.map (algebraMap F E), h_basis_component _ f.2⟩
  rw [h_geodesic_bound] at h
  rw [← h, exp_nilpotent_intertiner _ f.2]

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.hahn_series_linear_map
