import Proofs.nonarch_valuation_classes

noncomputable section

open Filter
open scoped Classical Pointwise

namespace bounded_height_framework.scheme_height_bounds.binary_tree.ae_strongly_measurable_and_finset_valuation

variable (hS : finite_set_valuation_properties_valuation_norm_height_bounds_3) {K : Type} [Field K] (A : Subfield K)
include hS

theorem valuation_of_finset_nonneg (τ : valuation_data_valuation_norm_height_bounds K) (S : Finset K) : 0 ≤ τ.sup_2 S := ((hS K S S).1 τ).1

theorem valuation_union_is_max (τ : valuation_data_valuation_norm_height_bounds K) (S T : Finset K) : τ.sup_2 (S ∪ T) = max (τ.sup_2 S) (τ.sup_2 T) :=
  ((hS K S T).1 τ).2.1

theorem valuation_of_singleton (τ : valuation_data_valuation_norm_height_bounds K) (a : K) : τ.sup_2 {a} = τ.v (τ.φ a) :=
  ((hS K {a} {a}).1 τ).2.2.2.1 a

theorem valuation_of_product_eventually_multiplicative (S T : Finset K) : ∀ᶠ τ in gen K, τ.sup_2 (S * T) = τ.sup_2 S * τ.sup_2 T :=
  (hS K S T).2.mono fun _ h => h.1

theorem valuation_of_nonzero_finset_eventually_positive {T : Finset K} (hT : ∃ t ∈ T, t ≠ 0) : ∀ᶠ τ in gen K, 0 < τ.sup_2 T :=
  (hS K T T).2.mono fun _ h => h.2.2 hT

theorem valuation_of_zero_finset_eventually_zero {T : Finset K} (hT : ¬∃ t ∈ T, t ≠ 0) : ∀ᶠ τ in gen K, τ.sup_2 T = 0 :=
  (hS K T T).2.mono fun τ h => le_antisymm (not_lt.1 fun h' => hT (h.2.1 h')) (valuation_of_finset_nonneg hS τ T)

omit hS in
theorem product_of_subsets_stays_in_subalgebra {S T : Finset K} (hS' : (S : Set K) ⊆ A) (hT : (T : Set K) ⊆ A) :
    ((S * T : Finset K) : Set K) ⊆ A := by
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.1 (Finset.mem_coe.1 hx)
  exact A.mul_mem (hS' ha) (hT hb)

omit hS in
theorem union_of_subsets_stays_in_subalgebra {S T : Finset K} (hS' : (S : Set K) ⊆ A) (hT : (T : Set K) ⊆ A) :
    ((S ∪ T : Finset K) : Set K) ⊆ A := by
  rw [Finset.coe_union]
  exact Set.union_subset hS' hT

omit hS in
theorem product_of_nonzero_finsets_has_nonzero {T T' : Finset K} (hT : ∃ t ∈ T, t ≠ 0) (hT' : ∃ t ∈ T', t ≠ 0) :
    ∃ t ∈ T * T', t ≠ 0 := by
  obtain ⟨t, ht, h0⟩ := hT
  obtain ⟨t', ht', k_nonneg⟩ := hT'
  exact ⟨t * t', Finset.mul_mem_mul ht ht', mul_ne_zero h0 k_nonneg⟩

omit hS in
theorem nonnegative_congruence_congruent {f g : valuation_data_valuation_norm_height_bounds K → ℝ} (hf : grid_index_type A f) (h : ∀ᶠ τ in gen K, f τ = g τ) : grid_index_type A g := by
  obtain ⟨S, T, hS', hT, ht, hf⟩ := hf
  exact ⟨S, T, hS', hT, ht, (hf.and h).mono fun τ h => h.2 ▸ h.1⟩

theorem ae_strongly_measurable_nonneg {f : valuation_data_valuation_norm_height_bounds K → ℝ} (hf : grid_index_type A f) : ∀ᶠ τ in gen K, 0 ≤ f τ := by
  obtain ⟨S, T, -, -, -, hf⟩ := hf
  exact hf.mono fun τ h => h ▸ div_nonneg (valuation_of_finset_nonneg hS τ S) (valuation_of_finset_nonneg hS τ T)

theorem ae_indicator_one_eq_one : ∀ᶠ τ in gen K, τ.sup_2 {1} = 1 :=
  phi_converges_to_ring_hom.one.mono fun τ h => by rw [valuation_of_singleton hS, h, map_one]

theorem ae_strongly_measurable_comp (f : ∀ τ : valuation_data_valuation_norm_height_bounds K, τ.k) (hf : polynomial_data_structure A f) : grid_index_type A fun τ => τ.v (f τ) := by
  obtain ⟨a, ha, hf⟩ := hf
  refine ⟨{a}, {1}, by simp [ha], by simp, ⟨1, Finset.mem_singleton_self _, one_ne_zero⟩, ?_⟩
  filter_upwards [hf, ae_indicator_one_eq_one hS] with τ h1 h2
  rw [h2, div_one, valuation_of_singleton hS, h1]

theorem ae_strongly_measurable_zero : grid_index_type A fun _ => (0 : ℝ) := by
  refine ⟨{0}, {1}, by simp, by simp,
    ⟨1, Finset.mem_singleton_self _, one_ne_zero⟩, ?_⟩
  filter_upwards [valuation_of_zero_finset_eventually_zero hS (T := {0}) (by simp)] with τ h
  rw [h, zero_div]

theorem dist_bound_with_unit_scale : grid_index_type A fun _ => (1 : ℝ) := by
  refine ⟨{1}, {1}, by simp, by simp,
    ⟨1, Finset.mem_singleton_self _, one_ne_zero⟩, ?_⟩
  filter_upwards [ae_indicator_one_eq_one hS] with τ h
  rw [h, div_one]

theorem ae_strongly_measurable_mul {f g : valuation_data_valuation_norm_height_bounds K → ℝ} (hf : grid_index_type A f) (hg : grid_index_type A g) : grid_index_type A fun τ => f τ * g τ := by
  obtain ⟨S, T, hSA, h_mem_4, ht, hf⟩ := hf
  obtain ⟨S', T', h_adjoin_le_2, h_d_t_eq, ht', hg⟩ := hg
  refine ⟨S * S', T * T', product_of_subsets_stays_in_subalgebra A hSA h_adjoin_le_2, product_of_subsets_stays_in_subalgebra A h_mem_4 h_d_t_eq, product_of_nonzero_finsets_has_nonzero ht ht', ?_⟩
  filter_upwards [hf, hg, valuation_of_product_eventually_multiplicative hS S S', valuation_of_product_eventually_multiplicative hS T T'] with τ h1 h2 h3 h4
  rw [h1, h2, h3, h4, div_mul_div_comm]

theorem ae_strongly_measurable_inv {f : valuation_data_valuation_norm_height_bounds K → ℝ} (hf : grid_index_type A f) : grid_index_type A fun τ => (f τ)⁻¹ := by
  obtain ⟨S, T, hSA, h_mem_4, ht, hf'⟩ := hf
  by_cases hs : ∃ s ∈ S, s ≠ 0
  · exact ⟨T, S, h_mem_4, hSA, hs, hf'.mono fun τ h => by show (f τ)⁻¹ = _; rw [h, inv_div]⟩
  · refine nonnegative_congruence_congruent A (ae_strongly_measurable_zero hS A) ?_
    filter_upwards [hf', valuation_of_zero_finset_eventually_zero hS hs] with τ h1 h2
    rw [h1, h2, zero_div, inv_zero]

theorem nonnegative_congruence_max {f g : valuation_data_valuation_norm_height_bounds K → ℝ} (hf : grid_index_type A f) (hg : grid_index_type A g) :
    grid_index_type A fun τ => max (f τ) (g τ) := by
  obtain ⟨S, T, hSA, h_mem_4, ht, hf⟩ := hf
  obtain ⟨S', T', h_adjoin_le_2, h_d_t_eq, ht', hg⟩ := hg
  refine ⟨S * T' ∪ S' * T, T * T', union_of_subsets_stays_in_subalgebra A (product_of_subsets_stays_in_subalgebra A hSA h_d_t_eq) (product_of_subsets_stays_in_subalgebra A h_adjoin_le_2 h_mem_4),
    product_of_subsets_stays_in_subalgebra A h_mem_4 h_d_t_eq, product_of_nonzero_finsets_has_nonzero ht ht', ?_⟩
  filter_upwards [hf, hg, valuation_of_product_eventually_multiplicative hS S T', valuation_of_product_eventually_multiplicative hS S' T, valuation_of_product_eventually_multiplicative hS T T',
    valuation_of_nonzero_finset_eventually_positive hS ht, valuation_of_nonzero_finset_eventually_positive hS ht'] with τ h1 h2 h3 h4 h5 hb hd
  rw [h1, h2, valuation_union_is_max hS, h3, h4, h5, ← max_div_div_right (mul_pos hb hd).le,
    mul_div_mul_right _ _ hd.ne', mul_comm (τ.sup_2 T) (τ.sup_2 T'), mul_div_mul_right _ _ hb.ne']

omit hS in
theorem min_eq_inv_max_inv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : min a b = (max a⁻¹ b⁻¹)⁻¹ := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_left (inv_anti₀ ha h), inv_inv]
  · rw [min_eq_right h, max_eq_right (inv_anti₀ hb h), inv_inv]

theorem ae_strongly_measurable_min {f g : valuation_data_valuation_norm_height_bounds K → ℝ} (hf : grid_index_type A f) (hg : grid_index_type A g) :
    grid_index_type A fun τ => min (f τ) (g τ) := by
  obtain ⟨S, T, hSA, h_mem_4, ht, hf'⟩ := id hf
  obtain ⟨S', T', h_adjoin_le_2, h_d_t_eq, ht', hg'⟩ := id hg
  by_cases hs : ∃ s ∈ S, s ≠ 0
  · by_cases hs' : ∃ s ∈ S', s ≠ 0
    · refine nonnegative_congruence_congruent A (ae_strongly_measurable_inv hS A (nonnegative_congruence_max hS A (ae_strongly_measurable_inv hS A hf) (ae_strongly_measurable_inv hS A hg))) ?_
      filter_upwards [hf', hg', valuation_of_nonzero_finset_eventually_positive hS hs, valuation_of_nonzero_finset_eventually_positive hS hs', valuation_of_nonzero_finset_eventually_positive hS ht,
        valuation_of_nonzero_finset_eventually_positive hS ht'] with τ h1 h2 p1 p2 two_pow_le_ack_three pow_four_le_two_pow
      rw [min_eq_inv_max_inv (h1 ▸ div_pos p1 two_pow_le_ack_three) (h2 ▸ div_pos p2 pow_four_le_two_pow)]
    · refine nonnegative_congruence_congruent A (ae_strongly_measurable_zero hS A) ?_
      filter_upwards [hg', valuation_of_zero_finset_eventually_zero hS hs', ae_strongly_measurable_nonneg hS A hf] with τ h1 h2 h3
      rw [h1, h2, zero_div, min_eq_right h3]
  · refine nonnegative_congruence_congruent A (ae_strongly_measurable_zero hS A) ?_
    filter_upwards [hf', valuation_of_zero_finset_eventually_zero hS hs, ae_strongly_measurable_nonneg hS A hg] with τ h1 h2 h3
    rw [h1, h2, zero_div, min_eq_left h3]

theorem ae_strongly_measurable_pow {f : valuation_data_valuation_norm_height_bounds K → ℝ} (hf : grid_index_type A f) (n : ℕ) : grid_index_type A fun τ => f τ ^ n := by
  induction n with
  | zero => exact nonnegative_congruence_congruent A (dist_bound_with_unit_scale hS A) (Eventually.of_forall fun τ => (pow_zero _).symm)
  | succ n ih => exact nonnegative_congruence_congruent A (ae_strongly_measurable_mul hS A ih hf) (Eventually.of_forall fun τ => (pow_succ _ _).symm)

theorem product_of_integrable_functions (ι : Type) (s : Finset ι) (f : ι → valuation_data_valuation_norm_height_bounds K → ℝ) (hf : ∀ i ∈ s, grid_index_type A (f i)) :
    grid_index_type A fun τ => ∏ i ∈ s, f i τ := by
  induction s using Finset.induction_on with
  | empty => exact nonnegative_congruence_congruent A (dist_bound_with_unit_scale hS A) (Eventually.of_forall fun τ => Finset.prod_empty.symm)
  | insert a s ha ih =>
    refine nonnegative_congruence_congruent A (ae_strongly_measurable_mul hS A (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))) ?_
    exact Eventually.of_forall fun τ => by rw [Finset.prod_insert ha]

theorem iSup_of_sigma (ι : Type) [Finite ι] (f : ι → valuation_data_valuation_norm_height_bounds K → ℝ) (hf : ∀ i, grid_index_type A (f i)) :
    grid_index_type A fun τ => ⨆ i, f i τ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact nonnegative_congruence_congruent A (ae_strongly_measurable_zero hS A) (Eventually.of_forall fun τ => (Real.iSup_of_isEmpty _).symm)
  · have : Fintype ι := Fintype.ofFinite ι
    have key : ∀ (s : Finset ι) (hs : s.Nonempty), grid_index_type A fun τ => s.sup' hs fun i => f i τ := by
      intro s hs
      induction hs using Finset.Nonempty.cons_induction with
      | singleton a => exact nonnegative_congruence_congruent A (hf a) (Eventually.of_forall fun τ => (Finset.sup'_singleton _).symm)
      | cons a s ha hs ih =>
        refine nonnegative_congruence_congruent A (nonnegative_congruence_max hS A (hf a) ih) (Eventually.of_forall fun τ => ?_)
        rw [Finset.sup'_cons hs]
    exact nonnegative_congruence_congruent A (key Finset.univ Finset.univ_nonempty)
      (Eventually.of_forall fun τ => Finset.sup'_univ_eq_ciSup _)

theorem iInf_of_sigma (ι : Type) [Finite ι] (f : ι → valuation_data_valuation_norm_height_bounds K → ℝ) (hf : ∀ i, grid_index_type A (f i)) :
    grid_index_type A fun τ => ⨅ i, f i τ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact nonnegative_congruence_congruent A (ae_strongly_measurable_zero hS A) (Eventually.of_forall fun τ => (Real.iInf_of_isEmpty _).symm)
  · have : Fintype ι := Fintype.ofFinite ι
    have key : ∀ (s : Finset ι) (hs : s.Nonempty), grid_index_type A fun τ => s.inf' hs fun i => f i τ := by
      intro s hs
      induction hs using Finset.Nonempty.cons_induction with
      | singleton a => exact nonnegative_congruence_congruent A (hf a) (Eventually.of_forall fun τ => (Finset.inf'_singleton _).symm)
      | cons a s ha hs ih =>
        refine nonnegative_congruence_congruent A (ae_strongly_measurable_min hS A (hf a) ih) (Eventually.of_forall fun τ => ?_)
        rw [Finset.inf'_cons hs]
    exact nonnegative_congruence_congruent A (key Finset.univ Finset.univ_nonempty)
      (Eventually.of_forall fun τ => Finset.inf'_univ_eq_ciInf _)

end bounded_height_framework.scheme_height_bounds.binary_tree.ae_strongly_measurable_and_finset_valuation

namespace bounded_height_framework.scheme_height_bounds.binary_tree

open ae_strongly_measurable_and_finset_valuation in
theorem finite_set_valuation_implies_multiplicative_all_subfields : statement_e_implies_f := fun hS _ _ A =>
  { congr := fun _ _ hf h => nonnegative_congruence_congruent A hf h
    atom := ae_strongly_measurable_comp hS A
    zero := ae_strongly_measurable_zero hS A
    one := dist_bound_with_unit_scale hS A
    mul := fun _ _ => ae_strongly_measurable_mul hS A
    inv := fun _ => ae_strongly_measurable_inv hS A
    pow := fun _ n hf => ae_strongly_measurable_pow hS A hf n
    max := fun _ _ => nonnegative_congruence_max hS A
    min := fun _ _ => ae_strongly_measurable_min hS A
    prod := product_of_integrable_functions hS A
    sup := iSup_of_sigma hS A
    inf := iInf_of_sigma hS A }

end bounded_height_framework.scheme_height_bounds.binary_tree
