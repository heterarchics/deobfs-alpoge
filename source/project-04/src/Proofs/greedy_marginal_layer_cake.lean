module

public import Proofs.step_indicator_integrals

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.step_convolution_cross_integrals
variable {ι : Type*} [DecidableEq ι]

def cone_data_cone_fundamental_theory (g : Finset ι → ℝ) (f : ι → ℝ) (P : Finset ι) (m : ι → ℝ) : Prop :=
  ∀ c, g (P.filter fun i => c ≤ f i) = ∑ i ∈ P.filter fun i => c ≤ f i, m i

omit [DecidableEq ι] in
theorem cone_data_cone_fundamental_theory.fiber_norm_sum {g : Finset ι → ℝ} {f : ι → ℝ} {P : Finset ι} {m : ι → ℝ} (h : cone_data_cone_fundamental_theory g f P m) :
    g P = ∑ i ∈ P, m i := by
  obtain ⟨c, hc⟩ := (P.finite_toSet.image f).bddBelow
  have e : (P.filter fun i => c ≤ f i) = P := Finset.filter_true_of_mem fun i hi => hc (mem_image_of_mem f hi)
  simpa only [e] using h c

theorem cone_data_cone_fundamental_theory.good_set_insert {g : Finset ι → ℝ} {f : ι → ℝ} {P : Finset ι} {m : ι → ℝ} (h : cone_data_cone_fundamental_theory g f P m) {a : ι}
    (ha : a ∉ P) (least : ∀ i ∈ P, f a ≤ f i) :
    cone_data_cone_fundamental_theory g f (insert a P) (Function.update m a (g (insert a P) - g P)) := fun c => by
  have project_from_sum : ∀ D ⊆ P, ∑ i ∈ D, Function.update m a (g (Insert.insert a P) - g P) i = ∑ i ∈ D, m i :=
    fun D hD => Finset.sum_congr rfl fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem (hD hi) ha) _ _
  rw [Finset.filter_insert]
  split_ifs with hc
  · rw [Finset.filter_true_of_mem fun i hi => hc.trans (least i hi), Finset.sum_insert ha, project_from_sum P subset_rfl,
      Function.update_self, ← h.fiber_norm_sum, sub_add_cancel]
  · rw [project_from_sum _ (Finset.filter_subset _ _), h c]

theorem greedy_marginal_existence {g : Finset ι → ℝ} (h0 : g ∅ = 0) (f : ι → ℝ) (P : Finset ι) : ∃ m, cone_data_cone_fundamental_theory g f P m := by
  induction P using Finset.induction_on_min_value f with
  | empty => exact ⟨0, fun c => by simpa using h0⟩
  | insert a P ha least ih => exact ih.elim fun m hm => ⟨_, hm.good_set_insert ha least⟩

theorem greedy_marginal_subadditivity_bound [PartialOrder ι] {g : Finset ι → ℝ} (h0 : g ∅ = 0)
    (sup : ∀ D E : Finset ι, IsUpperSet (D : Set ι) → IsUpperSet (E : Set ι) → g D + g E ≤ g (D ∪ E) + g (D ∩ E))
    {f : ι → ℝ} (hf : StrictMono f) (P : Finset ι) (hP : IsUpperSet (P : Set ι)) :
    ∃ m, cone_data_cone_fundamental_theory g f P m ∧ ∀ D ⊆ P, IsUpperSet (D : Set ι) → g D ≤ ∑ i ∈ D, m i := by
  induction P using Finset.induction_on_min_value f with
  | empty => exact ⟨0, fun c => by simpa using h0, fun D hD _ => by simp [Finset.subset_empty.1 hD, h0]⟩
  | insert a P ha least ih =>
    have up : IsUpperSet (P : Set ι) := fun i j hij hi => by
      refine (Finset.mem_insert.1 (hP hij (Finset.mem_insert_of_mem hi))).resolve_left fun e => ?_
      subst e
      exact (hf (hij.lt_of_ne fun e => ha (e ▸ hi))).not_ge (least i hi)
    obtain ⟨m, hm, le⟩ := ih up
    refine ⟨_, hm.good_set_insert ha least, fun D hD hD' => ?_⟩
    have project_from_sum : ∑ i ∈ D ∩ P, Function.update m a (g (insert a P) - g P) i = ∑ i ∈ D ∩ P, m i :=
      Finset.sum_congr rfl fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem (Finset.mem_inter.1 hi).2 ha) _ _
    have low := le (D ∩ P) Finset.inter_subset_right (Finset.coe_inter D P ▸ hD'.inter up)
    by_cases h_a_le_d : a ∈ D
    · have union : D ∪ P = insert a P := (Finset.union_subset hD (Finset.subset_insert a P)).antisymm
        (Finset.insert_subset (Finset.mem_union_left P h_a_le_d) Finset.subset_union_right)
      have inter : insert a (D ∩ P) = D := by rw [← Finset.inter_insert_of_mem h_a_le_d, Finset.inter_eq_left.2 hD]
      have step := sup D P hD' up
      have sum := Finset.sum_insert (s := D ∩ P) (a := a) (f := Function.update m a (g (insert a P) - g P))
        (by simp [ha])
      rw [union] at step
      rw [inter, project_from_sum, Function.update_self] at sum
      linarith
    · have inter : D ∩ P = D := Finset.inter_eq_left.2 ((Finset.subset_insert_iff_of_notMem h_a_le_d).1 hD)
      rwa [← project_from_sum, inter] at low

variable [Fintype ι]

def layer_cake_function (g : Finset ι → ℝ) (f : ι → ℝ) (a : ℝ) : ℝ :=
  g (Finset.univ.filter fun i => a ≤ f i) - if a ≤ 0 then g Finset.univ else 0

omit [DecidableEq ι] in
theorem layer_cake_sum_formula (m f : ι → ℝ) : layer_cake_function (fun D => ∑ i ∈ D, m i) f = fun a => ∑ i, m i * step_indicator_diff_orthogonal_pair_lattice_steps (f i) a := by
  funext a
  simp only [layer_cake_function, step_indicator_diff_orthogonal_pair_lattice_steps, mul_sub, Finset.sum_sub_distrib, Finset.sum_filter, mul_ite, mul_one, mul_zero]
  split_ifs <;> simp

omit [DecidableEq ι] in
theorem layer_cake_integrable (m f : ι → ℝ) : Integrable (layer_cake_function (fun D => ∑ i ∈ D, m i) f) := by
  rw [layer_cake_sum_formula]
  exact integrable_finsetSum _ fun i _ => (integrable_prod_x _).const_mul _

omit [DecidableEq ι] in
theorem layer_cake_integral_formula (m f : ι → ℝ) : ∫ a, layer_cake_function (fun D => ∑ i ∈ D, m i) f a = ∑ i, m i * f i := by
  rw [layer_cake_sum_formula, integral_finsetSum _ fun i _ => (integrable_prod_x _).const_mul _]
  simp only [integral_const_mul, step_indicator_diff_integral_eq_s]

omit [DecidableEq ι] in
theorem cone_data_cone_fundamental_theory.layer_cake_agreement {g : Finset ι → ℝ} {f m : ι → ℝ} (h : cone_data_cone_fundamental_theory g f Finset.univ m) :
    layer_cake_function g f = layer_cake_function (fun D => ∑ i ∈ D, m i) f := by
  funext a
  rw [layer_cake_function, layer_cake_function, h a, h.fiber_norm_sum]

theorem integrable_mobius_function {g : Finset ι → ℝ} (h0 : g ∅ = 0) (f : ι → ℝ) : Integrable (layer_cake_function g f) := by
  obtain ⟨m, hm⟩ := greedy_marginal_existence h0 f Finset.univ
  rw [hm.layer_cake_agreement]
  exact layer_cake_integrable m f

theorem subadditive_mobius_integral [PartialOrder ι] {g : Finset ι → ℝ} (h0 : g ∅ = 0)
    (sup : ∀ D E : Finset ι, IsUpperSet (D : Set ι) → IsUpperSet (E : Set ι) → g D + g E ≤ g (D ∪ E) + g (D ∩ E))
    {f f' : ι → ℝ} (hf : Monotone f) (hf' : Monotone f') (strict : StrictMono fun i => f i + f' i) :
    (∫ a, layer_cake_function g f a) + ∫ a, layer_cake_function g f' a ≤ ∫ a, layer_cake_function g (fun i => f i + f' i) a := by
  obtain ⟨m, hm, le⟩ := greedy_marginal_subadditivity_bound h0 sup strict Finset.univ (by simpa using isUpperSet_univ)
  have bound : ∀ u : ι → ℝ, Monotone u → ∫ a, layer_cake_function g u a ≤ ∑ i, m i * u i := fun u hu => by
    rw [← layer_cake_integral_formula]
    refine integral_mono (integrable_mobius_function h0 u) (layer_cake_integrable m u) fun a => ?_
    rw [layer_cake_function, layer_cake_function, hm.fiber_norm_sum]
    refine sub_le_sub_right (le _ (Finset.subset_univ _) fun i j hij hi => ?_) _
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq] at hi ⊢
    exact hi.trans (hu hij)
  rw [hm.layer_cake_agreement, layer_cake_integral_formula]
  simp only [mul_add, Finset.sum_add_distrib]
  exact add_le_add (bound f hf) (bound f' hf')

end entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.step_convolution_cross_integrals
