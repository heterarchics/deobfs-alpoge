import Proofs.hypothesis_implication_chain_2

noncomputable section

open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.zeta_function_structure
open integral_covering_and_lifting

section value
variable {R : Type} [CommRing R]

private lemma coeff_neg_support_finite (z : R⸨X⸩) :
    (Function.support fun l : ℕ => z.coeff (-(l : ℤ))).Finite := by
  refine (Set.finite_Iic (-z.order).toNat).subset fun l hl => ?_
  by_contra h
  simp only [Set.mem_Iic, not_le] at h
  exact hl (HahnSeries.coeff_eq_zero_of_lt_order (by have := Int.self_le_toNat (-z.order); omega))

private lemma coeff_neg_support_mul_finite (p : ℕ → R) (z : R⸨X⸩) :
    (Function.support fun l : ℕ => z.coeff (-(l : ℤ)) * p l).Finite :=
  (coeff_neg_support_finite z).subset (Function.support_mul_subset_left _ _)

private lemma eval_neg_add (p : ℕ → R) (u v : R⸨X⸩) : gen_element_of_index_schanuel_main_existence p (u + v) = gen_element_of_index_schanuel_main_existence p u + gen_element_of_index_schanuel_main_existence p v := by
  unfold gen_element_of_index_schanuel_main_existence
  simp only [HahnSeries.coeff_add, add_mul]
  exact finsum_add_distrib (coeff_neg_support_mul_finite p u) (coeff_neg_support_mul_finite p v)

private lemma eval_neg_smul (p : ℕ → R) (r : R) (u : R⸨X⸩) : gen_element_of_index_schanuel_main_existence p (r • u) = r * gen_element_of_index_schanuel_main_existence p u := by
  unfold gen_element_of_index_schanuel_main_existence
  rw [mul_finsum' _ _ (coeff_neg_support_mul_finite p u)]
  simp only [HahnSeries.coeff_smul, smul_eq_mul, mul_assoc]

private lemma eval_chart_poly_apply {S : Type} [CommRing S] (φ : R →+* S) (p : ℕ → R) (z : R⸨X⸩) :
    φ (gen_element_of_index_schanuel_main_existence p z) = gen_element_of_index_schanuel_main_existence (φ ∘ p) (z.map φ) := by
  unfold gen_element_of_index_schanuel_main_existence
  rw [show φ (∑ᶠ l : ℕ, z.coeff (-(l : ℤ)) * p l) = φ.toAddMonoidHom (∑ᶠ l : ℕ, z.coeff (-(l : ℤ)) * p l) from rfl,
    AddMonoidHom.map_finsum _ (coeff_neg_support_mul_finite p z)]
  simp

end value

variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {g : ℕ}

private def neg_eval_linear_map (p : ℕ → K) : O⸨X⸩ →ₗ[O] K where
  toFun z := gen_element_of_index_schanuel_main_existence p (z.map (algebraMap O K))
  map_add' u v := by
    rw [← eval_neg_add]; congr 1; ext n; simp
  map_smul' c u := by
    rw [RingHom.id_apply, Algebra.smul_def, ← eval_neg_smul]; congr 1; ext n; simp [Algebra.smul_def]

private lemma neg_eval_linear_map_apply (p : ℕ → K) (z : O⸨X⸩) :
    neg_eval_linear_map p z = gen_element_of_index_schanuel_main_existence p (z.map (algebraMap O K)) := rfl

private lemma map_algebraMap_mul_x (u v : O⸨X⸩) :
    (u * v).map (algebraMap O K) = u.map (algebraMap O K) * v.map (algebraMap O K) :=
  HahnSeries.map_mul (algebraMap O K).toNonUnitalRingHom

private lemma ring_subset_span_generators (D : step_function_structure_matrix_step_filtration_foundations O g) (hD : D.good_hypotheses) :
    (D.ring : Set O⸨X⸩) ⊆ Submodule.span O (Set.range D.f) := by
  have hmul : ∀ x y : O⸨X⸩, x ∈ Submodule.span O (Set.range D.f) → y ∈ Submodule.span O (Set.range D.f) →
      x * y ∈ Submodule.span O (Set.range D.f) := by
    intro x y hx hy
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      induction hy using Submodule.span_induction with
      | mem y hy => obtain ⟨j, rfl⟩ := hy; exact hD.mul i j
      | zero => simp
      | add u v _ _ hu frame_derivative_formula => rw [mul_add]; exact Submodule.add_mem _ hu frame_derivative_formula
      | smul r u _ hu =>
        rw [← HahnSeries.C_mul_eq_smul, mul_left_comm, HahnSeries.C_mul_eq_smul]
        exact Submodule.smul_mem _ _ hu
    | zero => simp
    | add u v _ _ hu frame_derivative_formula => rw [add_mul]; exact Submodule.add_mem _ hu frame_derivative_formula
    | smul r u _ hu =>
      rw [← HahnSeries.C_mul_eq_smul, mul_assoc, HahnSeries.C_mul_eq_smul]
      exact Submodule.smul_mem _ _ hu
  have house_one_le_one_house_function_and_theta_polynomials : (1 : O⸨X⸩) ∈ Submodule.span O (Set.range D.f) :=
    hD.one ▸ Submodule.subset_span ⟨0, rfl⟩
  intro y hy
  induction hy using Algebra.adjoin_induction with
  | mem x hx => exact Submodule.subset_span hx
  | algebraMap r =>
    have h := Submodule.smul_mem _ r house_one_le_one_house_function_and_theta_polynomials
    rw [← HahnSeries.C_mul_eq_smul, mul_one] at h
    have e : algebraMap O O⸨X⸩ r = HahnSeries.C r := by rw [HahnSeries.algebraMap_apply']; simp
    rw [SetLike.mem_coe, e]
    exact h
  | add u v _ _ hu frame_derivative_formula => exact Submodule.add_mem _ hu frame_derivative_formula
  | mul u v _ _ hu frame_derivative_formula => exact hmul u v hu frame_derivative_formula

private lemma span_sum_coeff_neg (D : step_function_structure_matrix_step_filtration_foundations O g) (hD : D.good_hypotheses) (c : ℕ →₀ O) {i : ℕ} (hi : i ∉ D.cardinality_delta_norm_bounds) :
    (c.sum fun l r => r • D.f l).coeff (-(i : ℤ)) = c i := by
  rw [Finsupp.sum, HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_smul, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · rw [hD.valuation_subring_span_decomposition i hi i hi]; simp
  · intro l _ hli
    by_cases hl : l ∈ D.cardinality_delta_norm_bounds
    · simp [hD.zero l hl]
    · rw [hD.valuation_subring_span_decomposition l hl i hi]; simp [Ne.symm hli]
  · intro h; simp [Finsupp.notMem_support_iff.mp h]

private lemma span_finite_truncation (D : step_function_structure_matrix_step_filtration_foundations O g) (hD : D.good_hypotheses) {z : O⸨X⸩} (hz : z ∈ Submodule.span O (Set.range D.f))
    {j : ℕ} (hj : 2 * g ≤ j) (h : ∀ i, j ≤ i → z.coeff (-(i : ℤ)) = 0) :
    z ∈ Submodule.span O (D.f '' Set.Iio j) := by
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hz
  refine Submodule.sum_mem _ fun l _ => ?_
  by_cases hl : l < j
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, hl, rfl⟩)
  · have hg : l ∉ D.cardinality_delta_norm_bounds := fun hg => by have := (hD.range l hg).2; omega
    have := h l (not_lt.mp hl)
    rw [span_sum_coeff_neg D hD c hg] at this
    simp [this]

private lemma weierstrass_order_leading_coeff [Nontrivial O] {k : ℕ} {y : O⸨X⸩} (hy : leading_term_at_k k y) :
    y.order = -(k : ℤ) ∧ y.leadingCoeff = 1 := by
  have kernel_nonzero : y.coeff (-(k : ℤ)) ≠ 0 := by rw [hy.1]; exact one_ne_zero
  have hle := HahnSeries.order_le_of_coeff_ne_zero kernel_nonzero
  have independent_on_Z : -(k : ℤ) ≤ y.order := by
    by_contra h'
    exact (HahnSeries.coeff_order_eq_zero.not.mpr (HahnSeries.ne_zero_of_coeff_ne_zero kernel_nonzero))
      (hy.2 _ (not_le.mp h'))
  have ho : y.order = -(k : ℤ) := le_antisymm hle independent_on_Z
  exact ⟨ho, by rw [HahnSeries.leadingCoeff_eq, ho, hy.1]⟩

private lemma weierstrass_mul [Nontrivial O] {k m : ℕ} {y w : O⸨X⸩} (hy : leading_term_at_k k y) (hw : leading_term_at_k m w) :
    leading_term_at_k (k + m) (y * w) := by
  obtain ⟨hyo, opaque_theorem_in_namespace_Y⟩ := weierstrass_order_leading_coeff hy
  obtain ⟨hwo, hwl⟩ := weierstrass_order_leading_coeff hw
  have h1 : y.leadingCoeff * w.leadingCoeff ≠ 0 := by rw [opaque_theorem_in_namespace_Y, hwl, one_mul]; exact one_ne_zero
  have ho := HahnSeries.order_mul_of_ne_zero h1
  refine ⟨?_, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by rw [ho, hyo, hwo]; push_cast at hn ⊢; omega)⟩
  have := HahnSeries.coeff_mul_order_add_order y w
  rw [hyo, hwo, opaque_theorem_in_namespace_Y, hwl, one_mul] at this
  push_cast
  rwa [neg_add]

private lemma f_k_weierstrass (D : step_function_structure_matrix_step_filtration_foundations O g) (hD : D.good_hypotheses) {k : ℕ} (hk : 2 * g ≤ k) : leading_term_at_k k (D.f k) := by
  have hg : ∀ i, 2 * g ≤ i → i ∉ D.cardinality_delta_norm_bounds := fun i hi hg => by have := (hD.range i hg).2; omega
  refine ⟨by rw [hD.valuation_subring_span_decomposition k (hg k hk) k (hg k hk)]; simp, fun n hn => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = -(i : ℤ) := ⟨(-n).toNat, by omega⟩
  rw [hD.valuation_subring_span_decomposition k (hg k hk) i (hg i (by omega))]
  simp only [ite_eq_right_iff]
  omega

theorem main_theorem_hahn_series_coefficients_and_embeddings_3 : hypotheses_and_period_axioms_imply_number_field_data := by
  intro _ _ O K _ _ _ _ _ _ g a D p y hD hP ha hy h_nat_degree_bound_3 complex_sign_to_zmod2
  classical
  set φ := algebraMap O K
  have hinj : Function.Injective φ := IsFractionRing.injective O K
  have hf : ∀ l, neg_eval_linear_map p (D.f l) = p l := by
    intro l
    have h1 : (D.map φ).f 0 = 1 := by
      show (D.f 0).map φ = 1
      rw [hD.one]; ext n; simp [HahnSeries.coeff_one, apply_ite φ]
    have := hP.2.2 l 0
    rw [hP.1, mul_one, h1, mul_one] at this
    rw [neg_eval_linear_map_apply, this]; rfl
  have hff : ∀ l k, neg_eval_linear_map p (D.f l * D.f k) = p l * p k := by
    intro l k
    rw [neg_eval_linear_map_apply, map_algebraMap_mul_x, hP.2.2 l k]; rfl
  have h_derivations_map : ∀ k, ∀ z ∈ Submodule.span O (Set.range D.f), neg_eval_linear_map p (z * D.f k) = neg_eval_linear_map p z * p k := by
    intro k z hz
    induction hz using Submodule.span_induction with
    | mem x hx => obtain ⟨l, rfl⟩ := hx; rw [hff, hf]
    | zero => simp
    | add u v _ _ hu frame_derivative_formula => rw [add_mul, map_add, map_add, hu, frame_derivative_formula, add_mul]
    | smul r u _ hu =>
      have e : r • u * D.f k = r • (u * D.f k) := by
        rw [← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, mul_assoc]
      rw [e, map_smul, map_smul, hu, smul_mul_assoc]
  have h_deformation : ∀ s : Set ℕ, ∀ z ∈ Submodule.span O (D.f '' s),
      neg_eval_linear_map p z ∈ Submodule.span O (p '' s) := by
    intro s z hz
    have := Submodule.mem_map_of_mem (f := neg_eval_linear_map p) hz
    rw [Submodule.map_span, Set.image_image] at this
    simpa only [hf] using this
  obtain ⟨o, ho⟩ := complex_sign_to_zmod2
  have h_norm_bound_2 := ring_subset_span_generators D hD hy
  have hy' : neg_eval_linear_map p y = φ o := ho.symm
  set m := a + 2 * g
  set N := Submodule.span O (p '' Set.Iio m)
  have cubic_diophantine_bound_for_helper_fn : ∀ j, p j ∈ N := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      by_cases hj : j < m
      · exact Submodule.subset_span ⟨j, hj, rfl⟩
      have hk : 2 * g ≤ j - a := by omega
      have hmono := weierstrass_mul h_nat_degree_bound_3 (f_k_weierstrass D hD hk)
      rw [show a + (j - a) = j by omega] at hmono
      have h_filter_cond := f_k_weierstrass D hD (show 2 * g ≤ j by omega)
      set z := D.f j - y * D.f (j - a)
      have hz : z ∈ Submodule.span O (Set.range D.f) :=
        Submodule.sub_mem _ (Submodule.subset_span ⟨j, rfl⟩)
          (ring_subset_span_generators D hD (Subalgebra.mul_mem _ hy (Algebra.subset_adjoin ⟨j - a, rfl⟩)))
      have hz' : z ∈ Submodule.span O (D.f '' Set.Iio j) := by
        refine span_finite_truncation D hD hz (by omega) fun i hi => ?_
        rcases hi.lt_or_eq with hi | rfl
        · rw [HahnSeries.coeff_sub, h_filter_cond.2 _ (by omega), hmono.2 _ (by omega), sub_zero]
        · rw [HahnSeries.coeff_sub, h_filter_cond.1, hmono.1, sub_self]
      have hle : Submodule.span O (p '' Set.Iio j) ≤ N :=
        Submodule.span_le.mpr (by rintro _ ⟨l, hl, rfl⟩; exact ih l hl)
      have e : p j = neg_eval_linear_map p z + o • p (j - a) := by
        rw [map_sub, hf, mul_comm y, ← mul_comm, h_derivations_map _ y h_norm_bound_2, hy', Algebra.smul_def]
        ring
      rw [e]
      exact Submodule.add_mem _ (hle (h_deformation _ z hz')) (Submodule.smul_mem _ _ (ih _ (by omega)))
  have hrange : Submodule.span O (Set.range p) ≤ N :=
    Submodule.span_le.mpr (by rintro _ ⟨l, rfl⟩; exact cubic_diophantine_bound_for_helper_fn l)
  have h_patch : ∀ j, ∀ x ∈ N, p j • x ∈ N := by
    intro j x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, _, rfl⟩ := hx
      rw [smul_eq_mul, ← hff]
      have h := h_deformation Set.univ _ (show D.f j * D.f l ∈ Submodule.span O (D.f '' Set.univ) by
        rw [Set.image_univ]; exact ring_subset_span_generators D hD (Subalgebra.mul_mem _
          (Algebra.subset_adjoin ⟨j, rfl⟩) (Algebra.subset_adjoin ⟨l, rfl⟩)))
      rw [Set.image_univ] at h
      exact hrange h
    | zero => simp
    | add u v _ _ hu frame_derivative_formula => rw [smul_add]; exact Submodule.add_mem _ hu frame_derivative_formula
    | smul r u _ hu => rw [smul_comm]; exact Submodule.smul_mem _ _ hu
  have hint : ∀ j, IsIntegral O (p j) := by
    intro j
    refine isIntegral_of_smul_mem_submodule N ?_ (Submodule.fg_span ((Set.finite_Iio m).image p)) (p j) (h_patch j)
    intro hbot
    have h0 : p 0 ∈ N := cubic_diophantine_bound_for_helper_fn 0
    rw [hbot, Submodule.mem_bot, hP.1] at h0
    exact one_ne_zero h0
  choose p₀ hp₀ using fun j => IsIntegrallyClosed.isIntegral_iff.mp (hint j)
  have hp : φ ∘ p₀ = p := funext hp₀
  refine ⟨p₀, ⟨hinj ?_, fun j hj => hinj ?_, fun a' b' => hinj ?_⟩, hp⟩
  · rw [hp₀, hP.1, map_one]
  · rw [hp₀, hP.2.1 j hj, map_zero]
  · rw [map_mul, hp₀, hp₀, eval_chart_poly_apply, hp, hP.2.2 a' b', map_algebraMap_mul_x]; rfl

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.zeta_function_structure
