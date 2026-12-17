module
public import Proofs.valuation_subring_cover

@[expose] public section

namespace bounded_height_framework.V.extended_scheme_height_properties

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private lemma valuation_subring_condition_monotone {n m : ℕ} {S T : Set K} (h : S ⊆ T) {ω : tensor_exterior_power k K n m}
    (hω : is_expressible_over_set k n m S ω) : is_expressible_over_set k n m T ω := by
  obtain ⟨t, c, z, hc, hz, rfl⟩ := hω
  exact ⟨t, c, z, fun a => h (hc a), fun a e i => h (hz a e i), rfl⟩

private lemma valuation_condition_finite_witness {n m : ℕ} {S : Set K} {ω : tensor_exterior_power k K n m}
    (hω : is_expressible_over_set k n m S ω) :
    ∃ G : Finset K, (G : Set K) ⊆ S ∧ is_expressible_over_set k n m (G : Set K) ω := by
  classical
  obtain ⟨t, c, z, hc, hz, rfl⟩ := hω
  refine ⟨Finset.univ.image c ∪
    Finset.univ.image (fun p : Fin t × Fin m × Fin n => z p.1 p.2.1 p.2.2), ?_, t, c, z, ?_, ?_,
    rfl⟩
  · intro y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hy
      exact hc a
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hy
      exact hz _ _ _
  · intro a
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))
  · intro a e i
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a, e, i), Finset.mem_univ _, rfl⟩)

private lemma uniform_finite_witness_for_family {n m r : ℕ} {S : Set K}
    {ω : Fin r → tensor_exterior_power k K n m} (hω : ∀ i, is_expressible_over_set k n m S (ω i)) :
    ∃ G : Finset K, (G : Set K) ⊆ S ∧ ∀ i, is_expressible_over_set k n m (G : Set K) (ω i) := by
  classical
  choose G h_log_height_3 hG using fun i => valuation_condition_finite_witness (hω i)
  refine ⟨Finset.univ.biUnion G, ?_, fun i => valuation_subring_condition_monotone ?_ (hG i)⟩
  · intro y hy
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hy
    exact h_log_height_3 i hi
  · intro y hy
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hy⟩

private def ultrafilter_limit_valuation_subring_kahler_differential_scheme_theory {ι : Type} (U : Ultrafilter ι) (O : ι → ValuationSubring K) :
    ValuationSubring K where
  carrier := {y | ∀ᶠ j in (U : Filter ι), y ∈ O j}
  mul_mem' := by
    intro a b ha hb
    exact (Filter.Eventually.and ha hb).mono fun j h => mul_mem h.1 h.2
  one_mem' := Filter.Eventually.of_forall fun j => (O j).one_mem
  add_mem' := by
    intro a b ha hb
    exact (Filter.Eventually.and ha hb).mono fun j h => add_mem h.1 h.2
  zero_mem' := Filter.Eventually.of_forall fun j => (O j).zero_mem
  neg_mem' := by
    intro a ha
    exact Filter.Eventually.mono ha fun j h => neg_mem h
  mem_or_inv_mem' := fun y =>
    (Ultrafilter.eventually_or (f := U)).mp
      (Filter.Eventually.of_forall fun j => (O j).mem_or_inv_mem y)

private lemma finite_finset_cover_of_valuation_subrings (P : Finset K → Prop)
    (hP : ∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) →
      ∃ G, P G ∧ (G : Set K) ⊆ O) :
    ∃ F : Finset (Finset K), (∀ G ∈ F, P G) ∧ ∀ O : ValuationSubring K,
      (∀ a : k, algebraMap k K a ∈ O) → ∃ G ∈ F, (G : Set K) ⊆ O := by
  classical
  by_contra kernel_nonzero
  have key : ∀ F : Finset (Finset K), ∃ O : ValuationSubring K,
      (∀ a : k, algebraMap k K a ∈ O) ∧ ∀ G ∈ F, P G → ¬ (G : Set K) ⊆ O := by
    intro F
    by_contra h
    push Not at h
    refine kernel_nonzero ⟨F.filter P, fun G hG => (Finset.mem_filter.mp hG).2, fun O hO => ?_⟩
    obtain ⟨G, h_option_equiv_eq, hPG, obtain_witness_3⟩ := h O hO
    exact ⟨G, Finset.mem_filter.mpr ⟨h_option_equiv_eq, hPG⟩, obtain_witness_3⟩
  choose O intro_hypothesis hO using key
  let U : Ultrafilter (Finset (Finset K)) := Ultrafilter.of Filter.atTop
  let L : ValuationSubring K := ultrafilter_limit_valuation_subring_kahler_differential_scheme_theory U O
  obtain ⟨G, hPG, bound_result⟩ := hP L fun a => Filter.Eventually.of_forall fun F => intro_hypothesis F a
  have h1 : ∀ᶠ F in (U : Filter (Finset (Finset K))), (G : Set K) ⊆ O F := by
    have h : ∀ y ∈ G, ∀ᶠ F in (U : Filter (Finset (Finset K))), y ∈ O F := fun y hy => bound_result hy
    exact ((Filter.eventually_all_finset G).mpr h).mono fun F hF y hy => hF y hy
  have h2 : ∀ᶠ F in (U : Filter (Finset (Finset K))), G ∈ F :=
    Ultrafilter.of_le Filter.atTop
      ((Filter.eventually_ge_atTop {G}).mono fun F hF => hF (Finset.mem_singleton_self G))
  obtain ⟨F, spectrum_map_composition_2, zmod_two_2⟩ := (h1.and h2).exists
  exact hO F G zmod_two_2 hPG spectrum_map_composition_2

private noncomputable def bit_product_eval {N : ℕ} (g : Fin N → K) (b : ℕ) : K :=
  ∏ j : Fin N, if b.testBit j then g j else 1

private lemma bit_product_eval_zero {N : ℕ} (g : Fin N → K) : bit_product_eval g 0 = 1 := by
  simp [bit_product_eval]

private lemma bit_product_eval_power_of_two {N : ℕ} (g : Fin N → K) (j : Fin N) :
    bit_product_eval g (2 ^ (j : ℕ)) = g j := by
  simp [bit_product_eval, Nat.testBit_two_pow, Fin.val_inj]

private lemma bit_product_eval_nonzero {N : ℕ} {g : Fin N → K} (hg : ∀ j, g j ≠ 0) (b : ℕ) :
    bit_product_eval g b ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
  split_ifs
  · exact hg j
  · exact one_ne_zero

private lemma bit_product_toggling_identity {N : ℕ} (g : Fin N → K) (b : ℕ) (j : Fin N) :
    bit_product_eval g (b ^^^ 2 ^ (j : ℕ)) * (if b.testBit j then g j else 1) =
      bit_product_eval g b * (if b.testBit j then 1 else g j) := by
  unfold bit_product_eval
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ (fun i : Fin N => if b.testBit i then g i else 1)
      (Finset.mem_univ j)]
  have h_prod_bound : ∏ i ∈ Finset.univ.erase j, (if (b ^^^ 2 ^ (j : ℕ)).testBit i then g i else 1) =
      ∏ i ∈ Finset.univ.erase j, (if b.testBit i then g i else 1) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have hij : (j : ℕ) ≠ i := fun h => Finset.ne_of_mem_erase hi (Fin.ext h.symm)
    simp [Nat.testBit_xor, hij]
  rw [h_prod_bound]
  simp only [Nat.testBit_xor, Nat.testBit_two_pow, decide_true, Bool.xor_true]
  cases b.testBit j <;> simp <;> ring

private lemma bound_below_two_pow_n {N b : ℕ} (h : b < 2 ^ N) : b < 2 ^ N - 1 + 1 := by
  have := Nat.one_le_two_pow (n := N)
  omega

private noncomputable def encode_generators_as_valuation_sequence (Y : generating_tuple_data k K) {N : ℕ} (g : Fin N → K)
    (hg : ∀ j, g j ≠ 0) (hY : ∀ i, ∃ j, g j = Y.x i) : generating_tuple_data k K where
  M := 2 ^ N - 1
  x := fun b => bit_product_eval g b
  x_zero := bit_product_eval_zero g
  x_ne := fun b => bit_product_eval_nonzero hg b
  adjoin_eq_top_2 := by
    refine top_le_iff.mp (Y.adjoin_eq_top_2 ▸ IntermediateField.adjoin.mono _ _ _ ?_)
    rintro _ ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := hY i
    rw [← hj]
    refine ⟨⟨2 ^ (j : ℕ), bound_below_two_pow_n (Nat.pow_lt_pow_right (by norm_num) j.2)⟩,
      ?_⟩
    exact bit_product_eval_power_of_two g j

private lemma bit_inversion_subset (Y : generating_tuple_data k K) {N : ℕ} (g : Fin N → K)
    (hg : ∀ j, g j ≠ 0) (hY : ∀ i, ∃ j, g j = Y.x i) (b : Fin (2 ^ N - 1 + 1)) (j : Fin N) :
    (if (b : ℕ).testBit j then (g j)⁻¹ else g j) ∈ (encode_generators_as_valuation_sequence Y g hg hY).adjoin_subalgebra b := by
  have hb : (b : ℕ) < 2 ^ N := by have := b.2; have := Nat.one_le_two_pow (n := N); omega
  let b' : Fin (2 ^ N - 1 + 1) := ⟨(b : ℕ) ^^^ 2 ^ (j : ℕ), bound_below_two_pow_n
    (Nat.xor_lt_two_pow hb (Nat.pow_lt_pow_right (by norm_num) j.2))⟩
  have hmem : bit_product_eval g b' / bit_product_eval g b ∈ (encode_generators_as_valuation_sequence Y g hg hY).adjoin_subalgebra b :=
    Algebra.subset_adjoin ⟨b', rfl⟩
  have hx := bit_product_toggling_identity g b j
  have h0 := bit_product_eval_nonzero hg b
  have k_nonneg := bit_product_eval_nonzero hg b'
  split_ifs at hx ⊢ with h_unit_modulation
  · rw [mul_one] at hx
    rw [← hx, div_mul_cancel_left₀ k_nonneg] at hmem
    exact hmem
  · rw [mul_one] at hx
    rw [hx, mul_div_cancel_left₀ _ h0] at hmem
    exact hmem

private lemma subset_of_nonunits_valuation (Y : generating_tuple_data k K) {N : ℕ} (g : Fin N → K)
    (hg : ∀ j, g j ≠ 0) (hY : ∀ i, ∃ j, g j = Y.x i) (b : Fin (2 ^ N - 1 + 1))
    (q : PrimeSpectrum ((encode_generators_as_valuation_sequence Y g hg hY).adjoin_subalgebra b)) (O : ValuationSubring K)
    (hq : ∀ a : (encode_generators_as_valuation_sequence Y g hg hY).adjoin_subalgebra b, a ∈ q.asIdeal → (a : K) ∈ O.nonunits)
    (G : Finset K) (hG : ∀ y ∈ G, y ≠ 0 → ∃ j, g j = y) (obtain_witness_3 : (G : Set K) ⊆ O) :
    (G : Set K) ⊆ (encode_generators_as_valuation_sequence Y g hg hY).localization_denominators b q := by
  have house_one_le_one_house_function_and_theta_polynomials : (1 : (encode_generators_as_valuation_sequence Y g hg hY).adjoin_subalgebra b) ∉ q.asIdeal :=
    (Ideal.ne_top_iff_one _).mp q.isPrime.ne_top
  intro y hy
  by_cases hy0 : y = 0
  · exact ⟨1, house_one_le_one_house_function_and_theta_polynomials, by simp [hy0]⟩
  obtain ⟨j, rfl⟩ := hG y (Finset.mem_coe.mp hy) hy0
  have hc := bit_inversion_subset Y g hg hY b j
  split_ifs at hc with h_unit_modulation
  · refine ⟨⟨(g j)⁻¹, hc⟩, fun hmem => ?_, ?_⟩
    · rcases (ValuationSubring.inv_mem_nonunits_iff (A := O)).mp (hq _ hmem) with h | h
      · exact hg j h
      · exact h (obtain_witness_3 hy)
    · change (g j)⁻¹ * g j ∈ (encode_generators_as_valuation_sequence Y g hg hY).adjoin_subalgebra b
      rw [inv_mul_cancel₀ (hg j)]
      exact one_mem _
  · exact ⟨1, house_one_le_one_house_function_and_theta_polynomials, by simpa using hc⟩

theorem differential_form_localization_property_holds : differential_form_localization_property := by
  intro k K _ _ _ n m r ω ⟨Y⟩ hω
  classical
  obtain ⟨F, abs_fp_eq_fp, h_bounded_transversal⟩ := finite_finset_cover_of_valuation_subrings (k := k)
    (fun G : Finset K => ∀ i, is_expressible_over_set k n m (G : Set K) (ω i)) fun O hO => by
      obtain ⟨G, obtain_witness_3, hG⟩ := uniform_finite_witness_for_family fun i => hω i O hO
      exact ⟨G, hG, obtain_witness_3⟩
  let T : Finset K := (F.biUnion id ∪ Finset.univ.image Y.x).filter (· ≠ 0)
  let g : Fin T.card → K := fun j => (T.equivFin.symm j : K)
  have hg : ∀ j, g j ≠ 0 := fun j => (Finset.mem_filter.mp (T.equivFin.symm j).2).2
  have hT : ∀ y ∈ T, ∃ j, g j = y := fun y hy => ⟨T.equivFin ⟨y, hy⟩, by simp [g]⟩
  have hY : ∀ i, ∃ j, g j = Y.x i := fun i => hT _ (Finset.mem_filter.mpr
    ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)), Y.x_ne i⟩)
  refine ⟨encode_generators_as_valuation_sequence Y g hg hY, fun i b q => ?_⟩
  obtain ⟨O, a_in_o, h_ratio_in_o⟩ := Ideal.image_subset_nonunits_valuationSubring
    (A := ((encode_generators_as_valuation_sequence Y g hg hY).adjoin_subalgebra b).toSubring) q.asIdeal q.isPrime.ne_top
  obtain ⟨G, h_option_equiv_eq, obtain_witness_3⟩ :=
    h_bounded_transversal O fun a => a_in_o (((encode_generators_as_valuation_sequence Y g hg hY).adjoin_subalgebra b).algebraMap_mem a)
  refine valuation_subring_condition_monotone (subset_of_nonunits_valuation Y g hg hY b q O
    (fun a ha => h_ratio_in_o ⟨a, ha, rfl⟩) G (fun y hy hy0 => hT y (Finset.mem_filter.mpr
      ⟨Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨G, h_option_equiv_eq, hy⟩), hy0⟩)) obtain_witness_3) (abs_fp_eq_fp G h_option_equiv_eq i)

end bounded_height_framework.V.extended_scheme_height_properties
