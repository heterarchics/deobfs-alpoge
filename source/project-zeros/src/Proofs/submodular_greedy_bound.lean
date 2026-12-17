module

public import Proofs.step_indicator_integral

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.step_convolution_cross_integrals
variable {ι : Type*} [DecidableEq ι]

def greedy_marginal_property (g : Finset ι → ℝ) (f : ι → ℝ) (P : Finset ι) (m : ι → ℝ) : Prop :=
  ∀ c, g (P.filter fun i => c ≤ f i) = ∑ i ∈ P.filter fun i => c ≤ f i, m i

omit [DecidableEq ι] in
theorem greedy_marginal_property.total_index_sum {g : Finset ι → ℝ} {f : ι → ℝ} {P : Finset ι} {m : ι → ℝ}
    (h : greedy_marginal_property g f P m) :
    g P = ∑ i ∈ P, m i := by
  obtain ⟨c, hc⟩ := (P.image f).bddBelow
  simpa [Finset.filter_true_of_mem fun i hi => hc (Finset.mem_image_of_mem f hi)] using h c

theorem greedy_marginal_property.finprod_insert {g : Finset ι → ℝ} {f : ι → ℝ} {P : Finset ι} {m : ι → ℝ}
    (h : greedy_marginal_property g f P m) {a : ι}
    (ha : a ∉ P) (least : ∀ i ∈ P, f a ≤ f i) :
    greedy_marginal_property g f (insert a P) (Function.update m a (g (insert a P) - g P)) := by
  intro c
  by_cases hc : c ≤ f a
  · rw [Finset.filter_true_of_mem fun i hi =>
      (Finset.mem_insert.1 hi).elim (· ▸ hc) fun hi => hc.trans (least i hi),
      Finset.sum_insert ha, Function.update_self, Finset.sum_update_of_notMem ha, h.total_index_sum]
    ring
  · simp only [Finset.filter_insert, hc, ↓reduceIte]
    rw [h c, Finset.sum_update_of_notMem fun hi => ha (Finset.mem_filter.1 hi).1]

theorem exists_majorizing_function_for_submodular_g {g : Finset ι → ℝ} (h0 : g ∅ = 0) (f : ι → ℝ) (P : Finset ι) :
    ∃ m, greedy_marginal_property g f P m := by
  induction P using Finset.strongInduction with
  | H P ih =>
    rcases P.eq_empty_or_nonempty with rfl | kernel_nonzero_2
    · exact ⟨0, fun c => by simp [h0]⟩
    obtain ⟨a, ha, exists_orthogonal_nilpotent_element⟩ := P.exists_min_image f kernel_nonzero_2
    obtain ⟨m, hm⟩ := ih (P.erase a) (Finset.erase_ssubset ha)
    have hw := hm.finprod_insert (Finset.notMem_erase a P) fun i hi => exists_orthogonal_nilpotent_element i (Finset.mem_of_mem_erase hi)
    rw [Finset.insert_erase ha] at hw
    exact ⟨_, hw⟩

private theorem erase_preserves_upper_set [PartialOrder ι] {f : ι → ℝ} (hf : StrictMono f)
    {P D : Finset ι} (hD : IsUpperSet (D : Set ι)) (h_divisor : D ⊆ P) {a : ι}
    (exists_orthogonal_nilpotent_element : ∀ i ∈ P, f a ≤ f i) : IsUpperSet ((D.erase a : Finset ι) : Set ι) := by
  intro x y hxy hx
  rw [Finset.mem_coe, Finset.mem_erase] at hx ⊢
  refine ⟨?_, hD hxy hx.2⟩
  rintro rfl
  exact lt_irrefl _ ((hf (lt_of_le_of_ne hxy hx.1)).trans_le (exists_orthogonal_nilpotent_element x (h_divisor hx.2)))

theorem submodular_upper_set_bound [PartialOrder ι] {g : Finset ι → ℝ} (h0 : g ∅ = 0)
    (sup : ∀ D E : Finset ι, IsUpperSet (D : Set ι) → IsUpperSet (E : Set ι) →
      g D + g E ≤ g (D ∪ E) + g (D ∩ E))
    {f : ι → ℝ} (hf : StrictMono f) (P : Finset ι) (hP : IsUpperSet (P : Set ι)) :
    ∃ m, greedy_marginal_property g f P m ∧ ∀ D ⊆ P, IsUpperSet (D : Set ι) → g D ≤ ∑ i ∈ D, m i := by
  induction P using Finset.strongInduction with
  | H P ih =>
    rcases P.eq_empty_or_nonempty with rfl | kernel_nonzero_2
    · refine ⟨0, fun c => by simp [h0], fun D hD _ => ?_⟩
      simp [Finset.subset_empty.1 hD, h0]
    obtain ⟨a, ha, exists_orthogonal_nilpotent_element⟩ := P.exists_min_image f kernel_nonzero_2
    have hPa := erase_preserves_upper_set hf hP subset_rfl exists_orthogonal_nilpotent_element
    obtain ⟨m, hm, hle⟩ := ih (P.erase a) (Finset.erase_ssubset ha) hPa
    have hw := hm.finprod_insert (Finset.notMem_erase a P) fun i hi => exists_orthogonal_nilpotent_element i (Finset.mem_of_mem_erase hi)
    rw [Finset.insert_erase ha] at hw
    refine ⟨_, hw, fun D h_divisor hD => ?_⟩
    by_cases h_a_le_d : a ∈ D
    · have key := sup D (P.erase a) hD hPa
      rw [Finset.union_erase_of_mem h_a_le_d, Finset.union_eq_right.2 h_divisor, Finset.inter_erase,
        Finset.inter_eq_left.2 h_divisor] at key
      have h1 := hle (D.erase a) (Finset.erase_subset_erase a h_divisor)
        (erase_preserves_upper_set hf hD h_divisor exists_orthogonal_nilpotent_element)
      rw [← Finset.add_sum_erase D _ h_a_le_d, Function.update_self,
        Finset.sum_update_of_notMem (Finset.notMem_erase a D)]
      linarith
    · rw [Finset.sum_update_of_notMem h_a_le_d]
      exact hle D (Finset.subset_erase.2 ⟨h_divisor, h_a_le_d⟩) hD

variable [Fintype ι]

def layer_cake_function (g : Finset ι → ℝ) (f : ι → ℝ) (a : ℝ) : ℝ :=
  g (Finset.univ.filter fun i => a ≤ f i) - if a ≤ 0 then g Finset.univ else 0

omit [DecidableEq ι] in
theorem additive_function_expansion (m f : ι → ℝ) :
    layer_cake_function (fun D => ∑ i ∈ D, m i) f = fun a => ∑ i, m i * step_indicator_diff_orthogonal_pair_lattice_steps (f i) a := by
  funext a
  by_cases h : a ≤ 0 <;>
    simp [layer_cake_function, step_indicator_diff_orthogonal_pair_lattice_steps, h, mul_sub, Finset.sum_sub_distrib, Finset.sum_filter, mul_ite]

omit [DecidableEq ι] in
theorem additive_function_integrable (m f : ι → ℝ) : Integrable (layer_cake_function (fun D => ∑ i ∈ D, m i) f) := by
  rw [additive_function_expansion]
  exact integrable_finsetSum _ fun i _ => (integrable_sign_function (f i)).const_mul (m i)

omit [DecidableEq ι] in
theorem additive_function_integral_value (m f : ι → ℝ) :
    ∫ a, layer_cake_function (fun D => ∑ i ∈ D, m i) f a = ∑ i, m i * f i := by
  simp only [additive_function_expansion]
  rw [integral_finsetSum _ fun i _ => (integrable_sign_function (f i)).const_mul (m i)]
  exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul, integral_eq_s]

omit [DecidableEq ι] in
theorem greedy_marginal_property.majorize_implies_transform_equality {g : Finset ι → ℝ} {f m : ι → ℝ} (h : greedy_marginal_property g f Finset.univ m) :
    layer_cake_function g f = layer_cake_function (fun D => ∑ i ∈ D, m i) f := by
  funext a
  simp only [layer_cake_function, h a, h.total_index_sum]

theorem integrable_mobius_function {g : Finset ι → ℝ} (h0 : g ∅ = 0) (f : ι → ℝ) : Integrable (layer_cake_function g f) := by
  obtain ⟨m, hm⟩ := exists_majorizing_function_for_submodular_g h0 f Finset.univ
  rw [hm.majorize_implies_transform_equality]
  exact additive_function_integrable m f

private theorem majorize_implies_transform_inequality [PartialOrder ι] {g : Finset ι → ℝ} {f F m : ι → ℝ} (hf : Monotone f)
    (hw : greedy_marginal_property g F Finset.univ m)
    (hle : ∀ D ⊆ Finset.univ, IsUpperSet (D : Set ι) → g D ≤ ∑ i ∈ D, m i) (a : ℝ) :
    layer_cake_function g f a ≤ layer_cake_function (fun D => ∑ i ∈ D, m i) f a := by
  have := hle (Finset.univ.filter fun i => a ≤ f i) (Finset.subset_univ _)
    fun x y hxy hx => by simp_all; exact hx.trans (hf hxy)
  simp only [layer_cake_function, hw.total_index_sum]
  split_ifs <;> linarith

theorem submodular_integral_superadditivity [PartialOrder ι] {g : Finset ι → ℝ} (h0 : g ∅ = 0)
    (sup : ∀ D E : Finset ι, IsUpperSet (D : Set ι) → IsUpperSet (E : Set ι) →
      g D + g E ≤ g (D ∪ E) + g (D ∩ E))
    {f f' : ι → ℝ} (hf : Monotone f) (hf' : Monotone f')
    (strict : StrictMono fun i => f i + f' i) :
    (∫ a, layer_cake_function g f a) + ∫ a, layer_cake_function g f' a ≤ ∫ a, layer_cake_function g (fun i => f i + f' i) a := by
  obtain ⟨m, hw, hle⟩ := submodular_upper_set_bound h0 sup strict Finset.univ (by simp [isUpperSet_univ])
  have i_two_ge_one := integral_mono (integrable_mobius_function h0 f) (additive_function_integrable m f) (majorize_implies_transform_inequality hf hw hle)
  have alpha_plus_three_le_two_pow_i_two := integral_mono (integrable_mobius_function h0 f') (additive_function_integrable m f') (majorize_implies_transform_inequality hf' hw hle)
  rw [additive_function_integral_value] at i_two_ge_one alpha_plus_three_le_two_pow_i_two
  rw [hw.majorize_implies_transform_equality, additive_function_integral_value]
  simp only [mul_add, Finset.sum_add_distrib]
  linarith

end entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.step_convolution_cross_integrals
