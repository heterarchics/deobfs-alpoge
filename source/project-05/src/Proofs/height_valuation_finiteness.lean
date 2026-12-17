module
public import Proofs.height_separation_lift

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.algebraic_height_bounds

open NumberField IsDedekindDomain Module diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding MvPolynomial valuation_log_height_conjectures

variable {F : Type} [Field F] [NumberField F]

private lemma finite_set_nonunit_valuations {x : F} (hx : x ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F x ≠ 1}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) x).union
    (HeightOneSpectrum.Support.finite (𝓞 F) x⁻¹)).subset fun v boolean_component_weight => ?_
  rcases (show v.valuation F x ≠ 1 from boolean_component_weight).lt_or_gt with h | h
  · exact Or.inr (((v.valuation F).one_lt_val_iff (inv_ne_zero hx)).2 (by rwa [inv_inv]))
  · exact Or.inl h

private lemma finite_sum_subadditive_cover {α : Type*} {P Q R : α → Prop} {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hQ : {x | Q x}.Finite) (hR : {x | R x}.Finite)
    (h : ∀ x, P x → Q x ∨ R x) :
    ∑ᶠ (x) (_ : P x), f x ≤ ∑ᶠ (x) (_ : Q x), f x + ∑ᶠ (x) (_ : R x), f x := by
  classical
  have hP : {x | P x}.Finite := (hQ.union hR).subset h
  change ∑ᶠ x ∈ {x | P x}, f x ≤ ∑ᶠ x ∈ {x | Q x}, f x + ∑ᶠ x ∈ {x | R x}, f x
  rw [finsum_mem_eq_finite_toFinset_sum f hP, finsum_mem_eq_finite_toFinset_sum f hQ,
    finsum_mem_eq_finite_toFinset_sum f hR, ← Finset.sum_union_inter]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => hf x).trans
    (le_add_of_nonneg_right (Finset.sum_nonneg fun x _ => hf x))
  simpa using h x (by simpa using hx)

private lemma finite_bad_places_tuple {N : ℕ} {e : Fin N → F} (he : mordell_heights_and_laurent_derivatives.distinct_nonzero_tuple e) :
    {v : HeightOneSpectrum (𝓞 F) | ¬ mordell_heights_and_laurent_derivatives.unit_valuation_at_e e v}.Finite := by
  refine ((Set.finite_iUnion fun a => finite_set_nonunit_valuations (he.2 a)).union
    (Set.finite_iUnion fun a => (Set.toFinite {b | a ≠ b}).biUnion fun b hb =>
      finite_set_nonunit_valuations (sub_ne_zero.2 (he.1.ne hb)))).subset fun v boolean_component_weight => ?_
  simp only [Set.mem_ofPred_eq, mordell_heights_and_laurent_derivatives.unit_valuation_at_e, not_forall, not_and_or] at boolean_component_weight
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  grind

private lemma finite_large_or_close_valuations {p q : Finset F} {z w : F} (hz : z ∉ p) (hw : w ∉ q) :
    {v : HeightOneSpectrum (𝓞 F) | 1 < v.valuation F z ∨ 1 < v.valuation F w ∨
      (∃ a ∈ p, v.valuation F (z - a) < 1) ∨ ∃ b ∈ q, v.valuation F (w - b) < 1}.Finite := by
  refine (((HeightOneSpectrum.Support.finite (𝓞 F) z).union
    (HeightOneSpectrum.Support.finite (𝓞 F) w)).union
    ((p.finite_toSet.biUnion fun a ha => finite_set_nonunit_valuations (F := F) (x := z - a)
      (sub_ne_zero.2 fun h => hz (h ▸ ha))).union
    (q.finite_toSet.biUnion fun b hb => finite_set_nonunit_valuations (F := F) (x := w - b)
      (sub_ne_zero.2 fun h => hw (h ▸ hb))))).subset ?_
  rintro v (h | h | ⟨a, ha, h⟩ | ⟨b, hb, h⟩)
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr (Or.inl (Set.mem_biUnion ha h.ne))
  · exact Or.inr (Or.inr (Set.mem_biUnion hb h.ne))

private lemma height_split_bound {N : ℕ} {p q : Finset F} {e : Fin N → F} (he : mordell_heights_and_laurent_derivatives.distinct_nonzero_tuple e)
    {S : Fin 2 → Finset (Fin N)} (h_regulator_bound : ∀ a ∈ S 0, e a ∈ p) (hS₁ : ∀ a ∈ S 1, e a ∈ q)
    {z w : F} (hz : z ∉ p) (hw : w ∉ q) :
    pair_decomposition_height_bounds.restricted_height_sum_pair_decomposition_height_bounds S e ![z, w] ≤ binomial_bounds_conjunction p q z w + mordell_heights_and_laurent_derivatives.bad_height_sum e := by
  rw [pair_decomposition_height_bounds.restricted_height_sum_pair_decomposition_height_bounds, binomial_bounds_conjunction, mordell_heights_and_laurent_derivatives.bad_height_sum, ← add_div]
  refine div_le_div_of_nonneg_right (finite_sum_subadditive_cover (fun v => Real.log_natCast_nonneg _)
    (finite_large_or_close_valuations hz hw) (finite_bad_places_tuple he) ?_) (Nat.cast_nonneg _)
  rintro v (⟨a, h⟩ | ⟨i, h⟩ | ⟨a, b, hab, h⟩ | ⟨i, a, ha, h⟩)
  · exact Or.inr fun hg => h (hg a).1
  · fin_cases i
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inr fun hg => h.ne ((hg a).2 b hab)
  · fin_cases i
    · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨e a, h_regulator_bound a ha, h⟩)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨e a, hS₁ a ha, h⟩)))

private lemma aeval_unique_alg_equiv {σ R K : Type} [Unique σ] [CommRing R] [CommRing K]
    [Algebra R K] (t : σ → K) (f : Polynomial R) :
    aeval t ((uniqueAlgEquiv R σ).symm f) = Polynomial.aeval (t default) f := by
  rw [show (uniqueAlgEquiv R σ).symm f = f.toMvPolynomial default from rfl, aeval_toMvPolynomial]

private lemma unique_alg_equiv_preserves_bound {σ : Type} [Unique σ] {B : ℕ} {f : Polynomial ℤ}
    (hf : int_poly_bounded_by B f) : bounded_height_number_field_structure (2 * B) ((uniqueAlgEquiv ℤ σ).symm f) := by
  have hcoeff : ∀ d, ((uniqueAlgEquiv ℤ σ).symm f).coeff d = f.coeff (d default) :=
    coeff_uniqueAlgEquiv_symm ℤ f
  have habs : ∀ n, (f.coeff n).natAbs ≤ B := fun n => by
    have h := hf.2 n
    rw [← Int.natCast_natAbs] at h
    exact_mod_cast h
  constructor
  · refine Finset.sup_le fun d hd => ?_
    rw [Finsupp.unique_single d, Finsupp.sum_single_index rfl]
    have hd' : f.coeff (d default) ≠ 0 := by rwa [← hcoeff, ← MvPolynomial.mem_support_iff]
    exact (Polynomial.le_natDegree_of_ne_zero hd').trans (hf.1.trans (by omega))
  · rw [Finset.sum_nbij' (fun d => d default) (fun n => Finsupp.single default n)
      (g := fun n => (f.coeff n).natAbs) (t := f.support)
      (fun d hd => by rwa [Polynomial.mem_support_iff, ← hcoeff, ← MvPolynomial.mem_support_iff])
      (fun n hn => by rwa [MvPolynomial.mem_support_iff, hcoeff, Finsupp.single_eq_same,
        ← Polynomial.mem_support_iff])
      (fun d _ => (Finsupp.unique_single d).symm) (fun n _ => Finsupp.single_eq_same)
      (fun d _ => by rw [hcoeff])]
    calc ∑ n ∈ f.support, (f.coeff n).natAbs
        ≤ ∑ n ∈ Finset.range (f.natDegree + 1), (f.coeff n).natAbs :=
          Finset.sum_le_sum_of_subset Polynomial.supp_subset_range_natDegree_succ
      _ ≤ (B + 1) * B := by
          refine (Finset.sum_le_card_nsmul _ _ B fun n _ => habs n).trans ?_
          rw [Finset.card_range, smul_eq_mul]
          exact Nat.mul_le_mul_right _ (by have := hf.1; omega)
      _ ≤ 2 ^ B * 2 ^ B := Nat.mul_le_mul Nat.lt_two_pow_self Nat.lt_two_pow_self.le
      _ = 2 ^ (2 * B) := by rw [← pow_add, two_mul]

private lemma height_pairwise_sum_bound (hT : log_height_sum_bound_algebraic_height_bounds_2) {N : ℕ} (e : Fin N → F) (z w : F) :
    mordell_heights_and_laurent_derivatives.normalized_log_height_height_bounds_special_sets (mordell_heights_and_laurent_derivatives.prepend_one_append e ![z, w]) ≤ ∑ a, ht (e a) + ht z + ht w := by
  calc mordell_heights_and_laurent_derivatives.normalized_log_height_height_bounds_special_sets (mordell_heights_and_laurent_derivatives.prepend_one_append e ![z, w])
      ≤ (∑ i, Height.logHeight₁ (mordell_heights_and_laurent_derivatives.prepend_one_append e ![z, w] i)) / finrank ℚ F :=
        div_le_div_of_nonneg_right (hT F _ _) (Nat.cast_nonneg _)
    _ = ∑ i, ht (mordell_heights_and_laurent_derivatives.prepend_one_append e ![z, w] i) := by rw [Finset.sum_div]; rfl
    _ = ∑ a, ht (e a) + ht z + ht w := by
        rw [Fin.sum_univ_succ]
        simp only [mordell_heights_and_laurent_derivatives.prepend_one_append, Fin.cons_zero, Fin.cons_succ, height_one_height_bound_algebraic_independence, zero_add]
        rw [Fin.sum_univ_add]
        simp [Fin.sum_univ_two, add_assoc]

theorem main_result_87 : lift_preserves_pair_height_bound := by
  intro G G' hL hT volume_zero hMin combined_height hIn g F _ _ p q hF hp hq hp0 zero_character_bounded_denominator hpg denominator_exists hph h_choose_q z hz w hw
  classical
  have hG := hL.1
  set s := p ∪ q with hs
  let e : Fin s.card → F := fun a => (s.equivFin.symm a : F)
  have e_injective_2 : Function.Injective e := fun a b h => s.equivFin.symm.injective (Subtype.ext h)
  have he_eq : ∀ x (hx : x ∈ s), e (s.equivFin ⟨x, hx⟩) = x := by simp [e]
  have hframe : mordell_heights_and_laurent_derivatives.distinct_nonzero_tuple e := ⟨e_injective_2, fun a h => by
    have := (s.equivFin.symm a).2
    simp only [e] at h
    rw [h, hs, Finset.mem_union] at this
    exact this.elim hp0 zero_character_bounded_denominator⟩
  have h_ht_le_g : ∀ a, ht (e a) ≤ g := fun a =>
    (Finset.mem_union.1 (s.equivFin.symm a).2).elim (hph _) (h_choose_q _)
  have hN : s.card ≤ 2 * g := (Finset.card_union_le p q).trans (by omega)
  let P : Ideal (MvPolynomial (Fin s.card) ℚ) :=
    RingHom.ker (aeval e : MvPolynomial (Fin s.card) ℚ →ₐ[ℚ] F)
  have hP : mordell_heights_and_laurent_derivatives.prime_ideal_conditions P := ⟨RingHom.ker_isPrime _,
    fun a => by simp [P, RingHom.mem_ker, hframe.2 a],
    fun a b hab => by simp [P, RingHom.mem_ker, sub_eq_zero, e_injective_2.ne hab]⟩
  have hcard : ∀ t ⊆ s, (Finset.univ.filter fun a => e a ∈ t).card = t.card := by
    intro t ht
    rw [← Finset.card_image_of_injective _ e_injective_2]
    congr 1
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨a, ha, hax⟩ => hax ▸ ha,
      fun hx => ⟨_, (he_eq x (ht hx)).symm ▸ hx, he_eq x (ht hx)⟩⟩
  let S : Fin 2 → Finset (Fin s.card) :=
    ![Finset.univ.filter fun a => e a ∈ p, Finset.univ.filter fun a => e a ∈ q]
  have hS : ∀ i, (S i).Nonempty := by
    rw [Fin.forall_fin_two]
    exact ⟨Finset.card_pos.1 ((hcard p Finset.subset_union_left).symm ▸ hp.card_pos),
      Finset.card_pos.1 ((hcard q Finset.subset_union_right).symm ▸ hq.card_pos)⟩
  set g₁ := 2 * g + 2 + 2 * G g with hg₁
  have hbasis : independent_set_with_integer_witness g₁ P (Fin.elim0 : Fin 0 → Fin s.card) := by
    refine ⟨fun r hr => ?_, fun a => ?_⟩
    · rw [r.eq_C_of_isEmpty] at hr ⊢
      have h : r.coeff 0 = 0 := by simpa [P, RingHom.mem_ker] using hr
      simp [h]
    obtain ⟨f, c, hc, hfB, hfc⟩ := hMin g F (e a) hF.1 (h_ht_le_g a)
    have hf : Polynomial.aeval (e a) f = 0 := by
      rw [← Polynomial.aeval_map_algebraMap ℚ, algebraMap_int_eq, hfc, map_mul,
        minpoly.aeval, mul_zero]
    refine ⟨(uniqueAlgEquiv ℤ _).symm f, fun h0 => ?_, ?_, ?_⟩
    · have h : f = 0 := (uniqueAlgEquiv ℤ _).symm.injective (h0.trans (map_zero _).symm)
      rw [h, Polynomial.map_zero, eq_comm, mul_eq_zero, Polynomial.C_eq_zero] at hfc
      exact hfc.elim hc (minpoly.ne_zero (Algebra.IsIntegral.isIntegral _))
    · have hb := unique_alg_equiv_preserves_bound (σ := Option (Fin 0)) hfB
      exact ⟨hb.1.trans (by omega), hb.2.trans (Nat.pow_le_pow_right (by norm_num) (by omega))⟩
    · rw [RingHom.mem_ker, aeval_unique_alg_equiv]
      change aeval e (Polynomial.aeval (X a) f) = 0
      have h := Polynomial.aeval_algHom_apply
        ((aeval e : MvPolynomial (Fin s.card) ℚ →ₐ[ℚ] F).restrictScalars ℤ) (X a) f
      rw [AlgHom.coe_restrictScalars', aeval_X, hf] at h
      exact h.symm
  have hx : ∀ i, ∀ a ∈ S i, ![z, w] i ≠ e a := by
    rw [Fin.forall_fin_two]
    refine ⟨fun a ha h => hz ?_, fun a ha h => hw ?_⟩ <;>
      simp only [S, Matrix.cons_val_zero, Matrix.cons_val_one, Finset.mem_filter,
        Finset.mem_univ, true_and] at ha h <;> rwa [h]
  have hg1 : g ≤ G^[1] g := hG.le_iterate_self 1 g
  have sc_lower_bound : 2 ≤ G^[1] g := by have := hG.grows_at_least_b_plus_two g; simp only [Function.iterate_one]; omega
  have h2g : 2 * g ≤ G^[2] g := hG.entropy_subadditive sc_lower_bound hg1
  have hg0 : 2 * g + 2 ≤ G^[3] g := hG.c_plus_8_le_C h2g (hG.up sc_lower_bound (by norm_num : 1 ≤ 2))
  have h_two_g_le_iter : 2 * G g ≤ G^[2] g := hG.entropy_subadditive sc_lower_bound le_rfl
  have h_g1_le_iter : g₁ ≤ G^[4] g := hG.c_plus_8_le_C hg0 (hG.up h_two_g_le_iter (by norm_num : 2 ≤ 3))
  rcases hIn g₁ s.card 2 0 P Fin.elim0 (by omega) hP hbasis S hS F e ![z, w]
    (fun r hr => RingHom.mem_ker.1 hr) hframe hx with hE | key
  · left
    have happ : Fin.append (e ∘ (Fin.elim0 : Fin 0 → Fin s.card)) ![z, w] = ![z, w] := by
      funext i
      fin_cases i <;> rfl
    rw [happ] at hE
    exact eval_vanishes_monotone hE (hL.le (hG.iterate_bound_apply_g h_g1_le_iter) (by norm_num))
  right
  have hg₀ : s.card ≤ 2 * g + 2 := by omega
  have h_ht_ea_bound : ∀ a, ht (e a) ≤ ((2 * g + 2 : ℕ) : ℝ) := fun a =>
    (h_ht_le_g a).trans (by exact_mod_cast (by omega : g ≤ 2 * g + 2))
  have h₁ := combined_height (2 * g + 2) F s.card e (S 0) hg₀ h_ht_ea_bound e_injective_2.injOn z (hx 0)
  have h₂ := combined_height (2 * g + 2) F s.card e (S 1) hg₀ h_ht_ea_bound e_injective_2.injOn w (hx 1)
  have h_factorization_7 := height_split_bound hframe (S := S) (by simp [S]) (by simp [S]) hz hw
  have orthogonal_bracket_yields_scalar : ∑ a, ht (e a) ≤ 2 * g * g := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun a _ => h_ht_le_g a).trans ?_
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (Nat.cast_nonneg _)
  have h_sum_nonneg_4 : 0 ≤ ∑ a, ht (e a) := Finset.sum_nonneg fun a _ => height_elem_nonneg _
  have hε : 1 / ((g₁ : ℝ) + 1) ≤ 1 / ((g : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : g + 1 ≤ g₁ + 1))
  have hδ₀ : 0 ≤ 1 / ((g₁ : ℝ) + 1) := by positivity
  have hδ₁ : 1 / ((g₁ : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg g₁ : (0 : ℝ) ≤ g₁)]
  have hδ : 1 / ((g₁ : ℝ) + 1) * mordell_heights_and_laurent_derivatives.normalized_log_height_height_bounds_special_sets (mordell_heights_and_laurent_derivatives.prepend_one_append e ![z, w]) ≤
      2 * g * g + 1 / ((g : ℝ) + 1) * ht z + 1 / ((g : ℝ) + 1) * ht w := by
    have a₁ := mul_le_mul_of_nonneg_left (height_pairwise_sum_bound hT e z w) hδ₀
    have a₂ := mul_le_of_le_one_left h_sum_nonneg_4 hδ₁
    have a₃ := mul_le_mul_of_nonneg_right hε (height_elem_nonneg z)
    have a₄ := mul_le_mul_of_nonneg_right hε (height_elem_nonneg w)
    rw [mul_add, mul_add] at a₁
    linarith
  let Y : Finset F := Finset.univ.image e ∪
    (Finset.univ ×ˢ Finset.univ).image fun index_map_fin2_to_fin7 : Fin s.card × Fin s.card => e index_map_fin2_to_fin7.1 - e index_map_fin2_to_fin7.2
  have hY : ∀ y ∈ Y, ht y ≤ 2 * (g : ℝ) + 1 := by
    intro y hy
    simp only [Y, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
      and_self, true_and, Prod.exists] at hy
    rcases hy with ⟨a, rfl⟩ | ⟨a, b, rfl⟩
    · linarith [h_ht_le_g a, (Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    · linarith [ht_sub_le (e a) (e b), h_ht_le_g a, h_ht_le_g b, Real.log_two_lt_d9]
  obtain ⟨T, height_bound_witness, h_moller_condition⟩ := volume_zero F Y _ hY
  have h_continuous_ext : Y.card ≤ 2 * g + 2 * g * (2 * g) := by
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · exact Finset.card_image_le.trans (by simpa using hN)
    · exact Finset.card_image_le.trans (by simpa using Nat.mul_le_mul hN hN)
  have ht_result : mordell_heights_and_laurent_derivatives.bad_height_sum e ≤ 2 * ((2 * g + 2 * g * (2 * g) : ℕ) : ℝ) * (2 * g + 1) := by
    have hsub : {v | ¬ mordell_heights_and_laurent_derivatives.unit_valuation_at_e e v} ⊆ (T : Set (HeightOneSpectrum (𝓞 F))) := by
      intro v boolean_component_weight
      by_contra h_intro_63
      refine boolean_component_weight fun a => ⟨h_moller_condition v h_intro_63 _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem e (Finset.mem_univ a))) (hframe.2 a), fun b hab => h_moller_condition v h_intro_63 _
          (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(a, b), Finset.mem_univ _, rfl⟩))
          (sub_ne_zero.2 (e_injective_2.ne hab))⟩
    refine le_trans ?_ (height_bound_witness.trans ?_)
    · rw [mordell_heights_and_laurent_derivatives.bad_height_sum, sum_log_abs_norm_valuation_height_bounds_5]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      change ∑ᶠ v ∈ {v | ¬ mordell_heights_and_laurent_derivatives.unit_valuation_at_e e v}, _ ≤ _
      rw [finsum_mem_eq_finite_toFinset_sum _ (T.finite_toSet.subset hsub)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (by simpa using hsub)
        fun v _ _ => Real.log_natCast_nonneg _
    · have h_card_bound_33 : (Y.card : ℝ) ≤ ((2 * g + 2 * g * (2 * g) : ℕ) : ℝ) := by exact_mod_cast h_continuous_ext
      have : (0 : ℝ) ≤ 2 * g + 1 := by positivity
      nlinarith
  have hdisc : (G (g₁ + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤
      G (g₁ + g) * (1 + g) := by
    have h₀ : 0 ≤ Real.log |(discr F : ℝ)| := by
      rw [← Int.cast_abs]
      exact Real.log_intCast_nonneg _
    have nonvanishing_log_representation : Real.log |(discr F : ℝ)| ≤ g := by
      refine (Real.log_le_self (abs_nonneg _)).trans ?_
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast hF.2
    exact mul_le_mul (by exact_mod_cast hG.1 (by have := hF.1; omega)) (by linarith)
      (by linarith) (Nat.cast_nonneg _)
  have hgg : 2 * g * g ≤ G^[3] g := hG.entropy_subadditive h2g (hG.up hg1 (by norm_num : 1 ≤ 2))
  have iterate_bound_3 : 2 * g + 2 * g * (2 * g) ≤ G^[4] g :=
    hG.c_plus_8_le_C (hG.up h2g (by norm_num : 2 ≤ 3)) (hG.entropy_subadditive h2g h2g)
  have h_iterate_bound : 2 * (2 * g + 2 * g * (2 * g)) ≤ G^[5] g :=
    hG.entropy_subadditive (hG.up sc_lower_bound (by norm_num : 1 ≤ 4)) iterate_bound_3
  have h_multilinear_eq : 2 * g + 1 ≤ G^[3] g :=
    hG.c_plus_8_le_C h2g (hG.up (le_trans (by norm_num) sc_lower_bound) (by norm_num : 1 ≤ 2))
  have h_thousand_le : G (g₁ + g) ≤ G^[6] g :=
    hG.iterate_bound_apply_g (hG.c_plus_8_le_C h_g1_le_iter (hG.up hg1 (by norm_num : 1 ≤ 4)))
  have nat_cast_mul_eq : 1 + g ≤ G^[2] g := hG.c_plus_8_le_C (le_trans (by norm_num) sc_lower_bound) hg1
  have hK : 2 * (2 * g + 2 * g * (2 * g)) * (2 * g + 1) + 2 * g * g + G (g₁ + g) * (1 + g) +
      2 * G (2 * g + 2) ≤ G' g :=
    hL.le (hG.c_plus_8_le_C (hG.c_plus_8_le_C (hG.c_plus_8_le_C
      (hG.entropy_subadditive h_iterate_bound (hG.up h_multilinear_eq (by norm_num : 3 ≤ 5))) (hG.up hgg (by norm_num : 3 ≤ 6)))
      (hG.entropy_subadditive h_thousand_le (hG.up nat_cast_mul_eq (by norm_num : 2 ≤ 6))))
      (hG.up (hG.entropy_subadditive (hG.up sc_lower_bound (by norm_num : 1 ≤ 4)) (hG.iterate_bound_apply_g hg0))
        (by norm_num : 5 ≤ 8))) (by norm_num)
  have hK' : 2 * ((2 * g + 2 * g * (2 * g) : ℕ) : ℝ) * (2 * g + 1) + 2 * g * g +
      G (g₁ + g) * (1 + g) + 2 * G (2 * g + 2) ≤ G' g := by exact_mod_cast hK
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at key
  simp only [S, Matrix.cons_val_zero, Matrix.cons_val_one, hcard p Finset.subset_union_left,
    hcard q Finset.subset_union_right] at h₁ h₂ key
  linarith

end valuation_height_bounds_4.algebraic_height_bounds
