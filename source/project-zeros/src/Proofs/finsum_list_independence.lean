module
public import Proofs.multidimensional_sieve_approximation
public import Proofs.sieve_reindex_partition
public import Proofs.multicomplex_approximation
public import Proofs.height_bound_independence
public import Proofs.independent_component_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.encoding_fiber_decomposition

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.global_zeta_properties spectral_character_approximation.global_zeta_properties.partition_equidistribution

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

def finsum_list {ι : Type} (l : List ι) (p : ι → w.A.M.F) : w.A.M.F := (l.map p).foldr (· ⊞₂ ·) 0

theorem finsum_list_nil {ι : Type} (p : ι → w.A.M.F) : finsum_list [] p = 0 := rfl

theorem finsum_list_cons {ι : Type} (a : ι) (l : List ι) (p : ι → w.A.M.F) : finsum_list (a :: l) p = p a ⊞₂ finsum_list l p := rfl

theorem finsum_list_vanishes {ι : Type} (l : List ι) (p : ι → w.A.M.F) (hp : ∀ i ∈ l, (p i).step_mean = 0) :
    (finsum_list l p).step_mean = 0 := by
  induction l with
  | nil => exact step_function_structure_entropy_decomposition_determinant.F_map_mean_zero
  | cons a l ih =>
    rw [finsum_list_cons, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, hp a List.mem_cons_self, ih fun i hi => hp i (List.mem_cons_of_mem a hi), add_zero]

theorem finsum_list_measurable {ι Γ : Type} (Z : product_finite_type → Γ) (l : List ι) (p : ι → w.A.M.F) (hp : ∀ i ∈ l, stabilizer_of_coloring Z (p i)) :
    stabilizer_of_coloring Z (finsum_list l p) :=
  spectral_character_approximation.step_function_convolution_height.foldr_box_preservation Z p l hp

theorem indep_rearrange_sum {Γ Δ : Type} {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (h : Indep Z Z') {x x' y y' : w.A.M.F}
    (hx : x.step_mean = 0) (hx' : x'.step_mean = 0) (fx : stabilizer_of_coloring Z x) (fx' : stabilizer_of_coloring Z x') (successor_x : stabilizer_of_coloring Z' y) (h_exists_5 : stabilizer_of_coloring Z' y') :
    (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') :=
  (pythagorean_indep_families (W := w.A.toadmissible_structure_entropy_decomposition_determinant) h (zero_norm_implies_special_property hx) (zero_norm_implies_special_property hx')
    (zero_norm_implies_special_property (by rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, hx, hx', add_zero])) fx fx' successor_x h_exists_5).2.2

theorem indep_pythagorean {Γ Δ : Type} {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (h : Indep Z Z') {x y : w.A.M.F}
    (hx : x.step_mean = 0) (fx : stabilizer_of_coloring Z x) (successor_x : stabilizer_of_coloring Z' y) : norm_from_origin (x ⊞₂ y) ^ 2 = norm_from_origin x ^ 2 + norm_from_origin y ^ 2 := by
  have h0 : (0 : w.A.M.F).step_mean = 0 := step_function_structure_entropy_decomposition_determinant.F_map_mean_zero
  have h1 := (pythagorean_indep_families (W := w.A.toadmissible_structure_entropy_decomposition_determinant) h (zero_norm_implies_special_property hx) (zero_norm_implies_special_property h0)
    (zero_norm_implies_special_property (by rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, hx, h0, add_zero])) fx (filtration_data_field_galois_approximation.holds_for_zero_good_regime_eventual_bounds Z) successor_x (filtration_data_field_galois_approximation.holds_for_zero_good_regime_eventual_bounds Z')).1
  rw [op_zero_right] at h1
  simpa [norm_from_origin] using h1

theorem binary_split_by_predicate {ι Γ Δ : Type} (l : List ι) (p : ι → w.A.M.F) (c : ι → Prop) [DecidablePred c]
    {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (h : Indep Z Z') (hm : ∀ i ∈ l, (p i).step_mean = 0)
    (opaque_X_property_from_group_data : ∀ i ∈ l, c i → stabilizer_of_coloring Z (p i)) (hout : ∀ i ∈ l, ¬ c i → stabilizer_of_coloring Z' (p i)) :
    finsum_list l p = finsum_list (l.filter fun i => decide (c i)) p ⊞₂ finsum_list (l.filter fun i => !decide (c i)) p := by
  induction l with
  | nil => simp [finsum_list_nil, op_zero_right]
  | cons a l ih =>
    have hm' : ∀ i ∈ l, (p i).step_mean = 0 := fun i hi => hm i (List.mem_cons_of_mem a hi)
    have torsion_pow_bound : ∀ i ∈ l, c i → stabilizer_of_coloring Z (p i) := fun i hi => opaque_X_property_from_group_data i (List.mem_cons_of_mem a hi)
    have ideal_exclusion_hypothesis : ∀ i ∈ l, ¬ c i → stabilizer_of_coloring Z' (p i) := fun i hi => hout i (List.mem_cons_of_mem a hi)
    have unitary_inverse_product : (finsum_list (l.filter fun i => decide (c i)) p).step_mean = 0 :=
      finsum_list_vanishes _ p fun i hi => hm' i (List.mem_of_mem_filter hi)
    have hfc : stabilizer_of_coloring Z (finsum_list (l.filter fun i => decide (c i)) p) :=
      finsum_list_measurable Z _ p fun i hi => torsion_pow_bound i (List.mem_of_mem_filter hi) (by simpa using (List.mem_filter.mp hi).2)
    have bilinear_form_neg_left : stabilizer_of_coloring Z' (finsum_list (l.filter fun i => !decide (c i)) p) :=
      finsum_list_measurable Z' _ p fun i hi => ideal_exclusion_hypothesis i (List.mem_of_mem_filter hi) (by simpa using (List.mem_filter.mp hi).2)
    rw [finsum_list_cons, ih hm' torsion_pow_bound ideal_exclusion_hypothesis]
    by_cases hc : c a
    · simp only [List.filter_cons, hc, decide_true, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, finsum_list_cons]
      have e := indep_rearrange_sum h (hm a List.mem_cons_self) unitary_inverse_product (opaque_X_property_from_group_data a List.mem_cons_self hc) hfc
        (filtration_data_field_galois_approximation.holds_for_zero_good_regime_eventual_bounds Z') bilinear_form_neg_left
      simpa only [op_zero_right, midpoint_zero_left] using e
    · simp only [List.filter_cons, hc, decide_false, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, finsum_list_cons]
      have e := indep_rearrange_sum h step_function_structure_entropy_decomposition_determinant.F_map_mean_zero unitary_inverse_product (filtration_data_field_galois_approximation.holds_for_zero_good_regime_eventual_bounds Z) hfc
        (hout a List.mem_cons_self hc) bilinear_form_neg_left
      simpa only [op_zero_right, midpoint_zero_left] using e

theorem grouped_binary_product_decomposition {ι κ : Type} [DecidableEq κ] {A B : κ → Type} (p : ι → w.A.M.F) (b : ι → κ)
    (filtered_substitution_set : ∀ k, product_finite_type → A k) (h_b : ∀ k, product_finite_type → B k) (hind : ∀ k, Indep (filtered_substitution_set k) (h_b k))
    (hm : ∀ i, (p i).step_mean = 0) (opaque_X_property_from_group_data : ∀ k i, b i = k → stabilizer_of_coloring (filtered_substitution_set k) (p i))
    (hout : ∀ k i, b i ≠ k → stabilizer_of_coloring (h_b k) (p i)) :
    ∀ (K : List κ), K.Nodup → ∀ l : List ι, (∀ i ∈ l, b i ∈ K) →
      finsum_list l p = finsum_list K fun k => finsum_list (l.filter fun i => decide (b i = k)) p := by
  intro K
  induction K with
  | nil =>
    intro _ l hl
    have : l = [] := List.eq_nil_iff_forall_not_mem.mpr fun i hi => by simpa using hl i hi
    subst this
    rfl
  | cons k K ih =>
    intro hK l hl
    have h_log_le_sub_one_2 : k ∉ K := (List.nodup_cons.mp hK).1
    rw [binary_split_by_predicate l p (fun i => b i = k) (hind k) (fun i _ => hm i) (fun i _ hi => opaque_X_property_from_group_data k i hi)
      (fun i _ hi => hout k i hi), finsum_list_cons]
    congr 1
    rw [ih (List.nodup_cons.mp hK).2 _ (fun i hi => by
      have h1 := List.mem_filter.mp hi
      have h2 := hl i h1.1
      have h3 : b i ≠ k := by simpa using h1.2
      simpa [h3] using h2)]
    unfold finsum_list
    congr 1
    apply List.map_congr_left
    intro k' hk'
    have kernel_nonzero_2 : k' ≠ k := fun h => h_log_le_sub_one_2 (h ▸ hk')
    have hq : (List.filter (fun a => decide (b a = k') && !decide (b a = k)) l) =
        List.filter (fun i => decide (b i = k')) l := by
      apply List.filter_congr
      intro i _
      by_cases h : b i = k'
      · simp [h, kernel_nonzero_2]
      · simp [h]
    rw [List.filter_filter, hq]

theorem binary_product_pair {ι : Type} [DecidableEq ι] {l : List ι} (hl : l.Nodup) {a c : ι} (hac : a ≠ c)
    (hmem : ∀ i, i ∈ l ↔ i = a ∨ i = c) (p : ι → w.A.M.F) : finsum_list l p = p a ⊞₂ p c := by
  have hf : l.toFinset = {a, c} := by
    ext i
    simp [hmem]
  have hlen : l.length = 2 := by
    rw [← List.toFinset_card_of_nodup hl, hf, Finset.card_pair hac]
  obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp hlen
  have hxy : x ≠ y := by simpa using hl
  have hx := (hmem x).mp (by simp)
  have hy := (hmem y).mp (by simp)
  rw [finsum_list_cons, finsum_list_cons, finsum_list_nil, op_zero_right]
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hxy
  · rfl
  · exact op_commutativity _ _
  · exact absurd rfl hxy

theorem binary_product_singleton {ι : Type} [DecidableEq ι] {l : List ι} (hl : l.Nodup) {a : ι} (hmem : ∀ i, i ∈ l ↔ i = a)
    (p : ι → w.A.M.F) : finsum_list l p = p a := by
  have hf : l.toFinset = {a} := by
    ext i
    simp [hmem]
  have hlen : l.length = 1 := by
    rw [← List.toFinset_card_of_nodup hl, hf, Finset.card_singleton]
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hlen
  have hx := (hmem x).mp (by simp)
  subst hx
  rw [finsum_list_cons, finsum_list_nil, op_zero_right]

theorem binary_product_congruence {ι : Type} (l : List ι) {p q : ι → w.A.M.F} (h : ∀ i ∈ l, p i = q i) : finsum_list l p = finsum_list l q := by
  unfold finsum_list
  rw [List.map_congr_left h]

theorem binary_product_norm_squared {κ : Type} [Fintype κ] [DecidableEq κ] {Γ : κ → Type} [∀ k, Fintype (Γ k)]
    {X : product_finite_type → ∀ k, Γ k} (hX : uniform_random_variable X) (q : κ → w.A.M.F) (hm : ∀ k, (q k).step_mean = 0)
    (hf : ∀ k, stabilizer_of_coloring (fun o => X o k) (q k)) :
    ∀ l : List κ, l.Nodup → norm_from_origin (finsum_list l q) ^ 2 = (l.map fun k => norm_from_origin (q k) ^ 2).sum := by
  intro l
  induction l with
  | nil => intro _; simp [finsum_list_nil, norm_from_origin]
  | cons a l ih =>
    intro hl
    have implies_hecke_eigenvec_and_sl2_triple_3 : a ∉ l := (List.nodup_cons.mp hl).1
    have hsplit : uniform_random_variable (shifted_pair (fun o => X o a) fun o (β : {β // β ≠ a}) => X o β) :=
      matrix_word_data.composition_preserves_property_predicate_height_bounds (matrix_word_data.equiv_is_valid (Equiv.piSplitAt a Γ)) X hX
    have hind := uniform_random_variable.indep_2 hsplit
    have hfl : stabilizer_of_coloring (fun o (β : {β // β ≠ a}) => X o β) (finsum_list l q) := by
      apply finsum_list_measurable
      intro k hk
      have hka : k ≠ a := fun h => implies_hecke_eigenvec_and_sl2_triple_3 (h ▸ hk)
      refine stabilizer_of_coloring.mono (hf k) ?_
      intro ω ω' h
      exact congrFun h ⟨k, hka⟩
    rw [finsum_list_cons, indep_pythagorean hind (hm a) (hf a) hfl, ih (List.nodup_cons.mp hl).2, List.map_cons,
      List.sum_cons]

end spectral_character_approximation.encoding_fiber_decomposition
