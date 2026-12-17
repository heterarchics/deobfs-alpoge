import Proofs.tower_equidistribution_conjectures

open entropy_decomposition_determinant entropy_decomposition_determinant.finite_strict_complete_distance entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_2
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (alg_closure_zmod_p_unitary_approximation_setup orthogonal_idempotent_decomposition_unitary_approximation_setup gen_set_at_j)
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions (grid_index_type tree_node_tree_pullback_submodule computable_with_exp_bound weighted_finsupp_weight_graded_ideal_witt_constructions indicator_function_graded_ideal_witt_constructions)

noncomputable section
namespace bounded_height_framework.power_of_two_bounds_2.idempotent_and_weight_bounds

section Grading
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {κ : Type} (G : orthogonal_idempotent_decomposition_unitary_approximation_setup M κ)

theorem idempotent_empty_set_is_zero : G.probability_x ∅ = 0 := by simp [orthogonal_idempotent_decomposition_unitary_approximation_setup.probability_x]

open Classical in
theorem indicator_mul_orthogonal_idempotent (s : Set κ) (t : κ) :
    G.probability_x s * G.π t = if t ∈ s then G.π t else 0 := by
  rw [← G.indicator_singleton_x t, G.indicator_mul_inter]
  split_ifs with h
  · rw [Set.inter_eq_right.2 (Set.singleton_subset_iff.2 h)]
  · rw [Set.inter_singleton_eq_empty.2 h, idempotent_empty_set_is_zero]

open Classical in
theorem orthogonal_idempotent_product (t' t : κ) : G.π t' * G.π t = if t' = t then G.π t else 0 := by
  split_ifs with h
  · rw [h, G.idem]
  · exact G.greedy_orthogonal_outside _ _ h

theorem sum_of_orthogonal_idempotents_is_one : ∑ u ∈ G.π.support, G.π u = 1 := G.total

theorem indicator_as_sum_of_idempotents (s : Finset κ) : G.probability_x ↑s = ∑ u ∈ s, G.π u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [idempotent_empty_set_is_zero]
  | insert a s ha ih =>
    rw [Finset.coe_insert, Set.insert_eq, G.indicator_disjoint_union (by simpa using ha), G.indicator_singleton_x, ih,
      Finset.sum_insert ha]

theorem dist_squared_bound_instance (x y : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) (t t'' : κ) : G.π t'' * (x * y) * G.π t =
    ∑ u ∈ G.π.support, G.π t'' * x * G.π u * (G.π u * y * G.π t) := by
  calc G.π t'' * (x * y) * G.π t = G.π t'' * (x * (∑ u ∈ G.π.support, G.π u) * y) * G.π t := by
        rw [sum_of_orthogonal_idempotents_is_one, mul_one]
    _ = _ := by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        calc G.π t'' * (x * G.π u * y) * G.π t = G.π t'' * x * (G.π u * G.π u) * y * G.π t := by
              rw [G.idem]; simp only [mul_assoc]
          _ = _ := by simp only [mul_assoc]

theorem right_annihilation_by_idempotents_implies_zero {x : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} {t : κ} (h : ∀ t', G.π t' * x * G.π t = 0) :
    x * G.π t = 0 := by
  calc x * G.π t = (∑ u ∈ G.π.support, G.π u) * x * G.π t := by rw [sum_of_orthogonal_idempotents_is_one, one_mul]
    _ = 0 := by rw [Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_eq_zero fun u _ => h u

theorem annihilation_by_all_idempotents_implies_zero {x : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} (h : ∀ t t', G.π t' * x * G.π t = 0) :
    x = 0 := by
  calc x = x * ∑ u ∈ G.π.support, G.π u := by rw [sum_of_orthogonal_idempotents_is_one, mul_one]
    _ = 0 := by
        rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun u _ => right_annihilation_by_idempotents_implies_zero G (h u)

theorem mem_fixed_points_iff_idempotent_and_weight_bounds {s : Set κ} {x : Unit → M.tomatroid_structure_entropy_decomposition_determinant_2.W} :
    x ∈ (G.sub_2 s).1 ↔ ∀ i, (G.probability_x s).1 (x i) = x i := by
  refine ⟨?_, fun h => ⟨x, trivial, funext h⟩⟩
  rintro ⟨y, -, rfl⟩ i
  have e := congrArg (fun f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra => f.1 (y i)) (G.indicator_mul_inter s s)
  simpa [Set.inter_self] using e

def ext_compatibility_structure [Add κ] (f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) (δ : κ) : Prop := ∀ t, f * G.π t = G.π (t + δ) * f

theorem intertwines_shift_rewrites_fixed_set [Add κ] {f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} {δ : κ} (hf : ext_compatibility_structure G f δ)
    (s : Set κ) : G.probability_x s * f = f * G.probability_x {t | t + δ ∈ s} := by
  classical
  calc G.probability_x s * f = ∑ u ∈ G.π.support, G.probability_x s * (f * G.π u) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, sum_of_orthogonal_idempotents_is_one, mul_one]
    _ = ∑ u ∈ G.π.support, f * (if u + δ ∈ s then G.π u else 0) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [hf u, ← mul_assoc, indicator_mul_orthogonal_idempotent]
        split_ifs
        · exact (hf u).symm
        · simp
    _ = f * G.probability_x {t | t + δ ∈ s} := by
        rw [← Finset.mul_sum]; simp [orthogonal_idempotent_decomposition_unitary_approximation_setup.probability_x, Finsupp.sum]

theorem intertwines_shift_commutes_fixed_set [Add κ] {f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} {δ : κ} (hf : ext_compatibility_structure G f δ)
    {s : Set κ} (hs : ∀ t, t + δ ∈ s ↔ t ∈ s) : Commute f (G.probability_x s) := by
  rw [Commute, SemiconjBy, intertwines_shift_rewrites_fixed_set G hf, show {t | t + δ ∈ s} = s from Set.ext hs]

theorem ext_compatibility_structure.mul [AddSemigroup κ] {f g : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} {δ δ' : κ} (hf : ext_compatibility_structure G f δ)
    (hg : ext_compatibility_structure G g δ') : ext_compatibility_structure G (f * g) (δ' + δ) := fun t => by
  rw [mul_assoc, hg t, ← mul_assoc, hf, mul_assoc, add_assoc]

theorem ext_compatibility_structure.pow [AddMonoid κ] {f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} {δ : κ} (hf : ext_compatibility_structure G f δ) (n : ℕ) :
    ext_compatibility_structure G (f ^ n) (n • δ) := by
  induction n with
  | zero => intro t; simp
  | succ n ih => rw [pow_succ, succ_nsmul']; exact ih.mul G hf

theorem mem_bot_iff_eq_zero_idempotent_and_weight_bounds {x : Unit → M.tomatroid_structure_entropy_decomposition_determinant_2.W} : x ∈ (⊥ : M.Sub Unit).1 ↔ x = 0 := by
  rw [Sub.sub_bot_coe, Submodule.mem_bot]

theorem mul_apply_idempotent_and_weight_bounds (f g : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) (w : M.tomatroid_structure_entropy_decomposition_determinant_2.W) : (f * g).1 w = f.1 (g.1 w) := rfl
end Grading

section weight_bound_idempotent_and_weight_bounds
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {ι : Type} {dep : ι → ℕ} (G : orthogonal_idempotent_decomposition_unitary_approximation_setup M (tree_node_tree_pullback_submodule dep → ℕ))
  {V : Type} [AddCommGroup V] [PartialOrder V] (wt : tree_node_tree_pullback_submodule dep → V)

def weight_bound_idempotent_and_weight_bounds (c c' : (tree_node_tree_pullback_submodule dep → ℕ) → V) (F : AddMonoidAlgebra M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra (grid_index_type dep))
    (w : V) : Prop :=
  ∀ a t t', G.π t' * F.coeff a * G.π t ≠ 0 → c t + w ≤ Finsupp.weight wt a + c' t'

variable {G wt} {c c' c'' : (tree_node_tree_pullback_submodule dep → ℕ) → V} {F F' : AddMonoidAlgebra M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra (grid_index_type dep)}
  {w w' : V}

theorem weight_bound_idempotent_and_weight_bounds.mono [IsOrderedAddMonoid V] (h : weight_bound_idempotent_and_weight_bounds G wt c c' F w) (hw : w' ≤ w) :
    weight_bound_idempotent_and_weight_bounds G wt c c' F w' :=
  fun a t t' kernel_nonzero => (add_le_add_right hw _).trans (h a t t' kernel_nonzero)

theorem weight_bound_zero : weight_bound_idempotent_and_weight_bounds G wt c c' 0 w := fun a t t' kernel_nonzero => by simp at kernel_nonzero

theorem weight_bound_idempotent_and_weight_bounds.add (h : weight_bound_idempotent_and_weight_bounds G wt c c' F w) (h' : weight_bound_idempotent_and_weight_bounds G wt c c' F' w) :
    weight_bound_idempotent_and_weight_bounds G wt c c' (F + F') w := by
  intro a t t' kernel_nonzero
  by_contra hlt
  apply kernel_nonzero
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add, add_mul,
    not_ne_iff.1 (mt (h a t t') hlt), not_ne_iff.1 (mt (h' a t t') hlt), add_zero]

theorem weight_bound_idempotent_and_weight_bounds.sub_2 (h : weight_bound_idempotent_and_weight_bounds G wt c c' F w) (h' : weight_bound_idempotent_and_weight_bounds G wt c c' F' w) :
    weight_bound_idempotent_and_weight_bounds G wt c c' (F - F') w := by
  intro a t t' kernel_nonzero
  by_contra hlt
  apply kernel_nonzero
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, mul_sub, sub_mul,
    not_ne_iff.1 (mt (h a t t') hlt), not_ne_iff.1 (mt (h' a t t') hlt), sub_zero]

theorem weight_bound_finset_sum_idempotent_and_weight_bounds {κ : Type} (s : Finset κ)
    {F : κ → AddMonoidAlgebra M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra (grid_index_type dep)} (h : ∀ k ∈ s, weight_bound_idempotent_and_weight_bounds G wt c c' (F k) w) :
    weight_bound_idempotent_and_weight_bounds G wt c c' (∑ k ∈ s, F k) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (weight_bound_zero : weight_bound_idempotent_and_weight_bounds G wt c c' 0 w)
  | insert k s hk ih =>
    rw [Finset.sum_insert hk]
    exact (h k (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem weight_bound_single {m : grid_index_type dep} {f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra}
    (h : ∀ t t', G.π t' * f * G.π t ≠ 0 → c t + w ≤ Finsupp.weight wt m + c' t') :
    weight_bound_idempotent_and_weight_bounds G wt c c' (AddMonoidAlgebra.single m f) w := by
  classical
  intro a t t' kernel_nonzero
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at kernel_nonzero
  split_ifs at kernel_nonzero with ha
  · subst ha; exact h t t' kernel_nonzero
  · simp at kernel_nonzero

theorem weight_bound_idempotent_and_weight_bounds.mul [IsOrderedAddMonoid V] (h' : weight_bound_idempotent_and_weight_bounds G wt c' c'' F' w')
    (h : weight_bound_idempotent_and_weight_bounds G wt c c' F w) : weight_bound_idempotent_and_weight_bounds G wt c c'' (F' * F) (w + w') := by
  classical
  intro a t t'' kernel_nonzero
  by_contra hlt
  apply kernel_nonzero
  rw [AddMonoidAlgebra.coeff_mul]
  simp only [Finsupp.sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_eq_zero fun a₁ _ => Finset.sum_eq_zero fun a₂ _ => ?_
  split_ifs with ha
  · rw [dist_squared_bound_instance]
    refine Finset.sum_eq_zero fun u _ => ?_
    by_contra hu
    have h₁ := h' a₁ u t'' (left_ne_zero_of_mul hu)
    have h₂ := h a₂ t u (right_ne_zero_of_mul hu)
    apply hlt
    rw [← ha, map_add]
    calc c t + (w + w') = c t + w + w' := (add_assoc _ _ _).symm
      _ ≤ Finsupp.weight wt a₂ + c' u + w' := by gcongr
      _ = Finsupp.weight wt a₂ + (c' u + w') := add_assoc _ _ _
      _ ≤ Finsupp.weight wt a₂ + (Finsupp.weight wt a₁ + c'' t'') := by gcongr
      _ = Finsupp.weight wt a₁ + Finsupp.weight wt a₂ + c'' t'' := by abel
  · simp

theorem weight_le_of_pointwise_le (hc : ∀ t, c t ≤ c' t) : weight_bound_idempotent_and_weight_bounds G wt c c' 1 0 := by
  rw [AddMonoidAlgebra.one_def]
  refine weight_bound_single fun t t' kernel_nonzero => ?_
  rw [mul_one, orthogonal_idempotent_product] at kernel_nonzero
  split_ifs at kernel_nonzero with ht
  · subst ht; simpa using hc t'
  · exact absurd rfl kernel_nonzero

theorem weight_bound_idempotent_and_weight_bounds.pow [IsOrderedAddMonoid V] (h : weight_bound_idempotent_and_weight_bounds G wt c c F w) (n : ℕ) :
    weight_bound_idempotent_and_weight_bounds G wt c c (F ^ n) (n • w) := by
  induction n with
  | zero => simpa using (weight_le_of_pointwise_le fun _ => le_rfl : weight_bound_idempotent_and_weight_bounds G wt c c 1 0)
  | succ n ih => rw [pow_succ, succ_nsmul']; exact ih.mul h

theorem weight_bound_idempotent_and_weight_bounds.weight_pow_sub_pow [IsOrderedAddMonoid V]
    {A B : AddMonoidAlgebra M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra (grid_index_type dep)} {x : V} (hA : weight_bound_idempotent_and_weight_bounds G wt c c A x)
    (hB : weight_bound_idempotent_and_weight_bounds G wt c c B x) (hAB : weight_bound_idempotent_and_weight_bounds G wt c c (A - B) (x + x)) (v : ℕ) :
    weight_bound_idempotent_and_weight_bounds G wt c c (A ^ v - B ^ v) ((v + 1) • x) := by
  induction v with
  | zero => rw [pow_zero, pow_zero, sub_self]; exact weight_bound_zero
  | succ v ih =>
    have e : A ^ (v + 1) - B ^ (v + 1) = A * (A ^ v - B ^ v) + (A - B) * B ^ v := by
      rw [pow_succ', pow_succ']; noncomm_ring
    rw [e]
    refine ((hA.mul ih).mono (le_of_eq ?_)).add (((hAB.mul (hB.pow v))).mono (le_of_eq ?_))
    · rw [succ_nsmul _ (v + 1)]
    · simp only [add_smul, one_smul, add_assoc]

theorem weight_single_of_shifted_bound {f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} {δ : tree_node_tree_pullback_submodule dep → ℕ} (hf : ext_compatibility_structure G f δ)
    (h : ∀ t, c t + w ≤ c' (t + δ)) : weight_bound_idempotent_and_weight_bounds G wt c c' (AddMonoidAlgebra.single 0 f) w := by
  refine weight_bound_single fun t t' kernel_nonzero => ?_
  rw [mul_assoc, hf t, ← mul_assoc, orthogonal_idempotent_product] at kernel_nonzero
  split_ifs at kernel_nonzero with ht
  · subst ht; simpa using h t
  · simp at kernel_nonzero

theorem weight_single_of_set_bound {s : Set (tree_node_tree_pullback_submodule dep → ℕ)} (h : ∀ t ∈ s, c t + w ≤ c' t) :
    weight_bound_idempotent_and_weight_bounds G wt c c' (AddMonoidAlgebra.single 0 (G.probability_x s)) w := by
  refine weight_bound_single fun t t' kernel_nonzero => ?_
  rw [mul_assoc, indicator_mul_orthogonal_idempotent] at kernel_nonzero
  split_ifs at kernel_nonzero with hs
  · rw [orthogonal_idempotent_product] at kernel_nonzero
    split_ifs at kernel_nonzero with ht
    · subst ht; simpa using h _ hs
    · simp at kernel_nonzero
  · simp at kernel_nonzero

theorem weight_single_basis_element [IsOrderedAddMonoid V] (β : tree_node_tree_pullback_submodule dep) :
    weight_bound_idempotent_and_weight_bounds G wt c c (AddMonoidAlgebra.single (Finsupp.single β 1) 1) (wt β) := by
  refine weight_bound_single fun t t' kernel_nonzero => ?_
  rw [mul_one, orthogonal_idempotent_product] at kernel_nonzero
  split_ifs at kernel_nonzero with ht
  · subst ht
    rw [Finsupp.weight_single, one_smul, add_comm]
  · simp at kernel_nonzero

theorem weight_zero_cost [IsOrderedAddMonoid V] (hw : ∀ a : grid_index_type dep, 0 ≤ Finsupp.weight wt a)
    (hc : ∀ t, 0 ≤ c' t) (F : AddMonoidAlgebra M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra (grid_index_type dep)) :
    weight_bound_idempotent_and_weight_bounds G wt (fun _ => 0) c' F 0 :=
  fun a _ t' _ => by simpa using add_nonneg (hw a) (hc t')
end weight_bound_idempotent_and_weight_bounds

section Weight
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {V : Type} [AddCommGroup V] (wt : tree_node_tree_pullback_submodule dep → V)

def complement_weight_sum_idempotent_and_weight_bounds (S : Finset (tree_node_tree_pullback_submodule dep)) (t : tree_node_tree_pullback_submodule dep → ℕ) : V := ∑ β ∈ Sᶜ, t β • wt β

theorem complement_weight_sum_univ_zero (t : tree_node_tree_pullback_submodule dep → ℕ) : complement_weight_sum_idempotent_and_weight_bounds wt Finset.univ t = 0 := by
  simp [complement_weight_sum_idempotent_and_weight_bounds]

theorem complement_weight_sum_in_set_unchanged {S : Finset (tree_node_tree_pullback_submodule dep)} {β : tree_node_tree_pullback_submodule dep} (hβ : β ∈ S) (n : ℕ)
    (t : tree_node_tree_pullback_submodule dep → ℕ) : complement_weight_sum_idempotent_and_weight_bounds wt S (t + Pi.single β n) = complement_weight_sum_idempotent_and_weight_bounds wt S t := by
  refine Finset.sum_congr rfl fun γ hγ => ?_
  have : γ ≠ β := fun e => (Finset.mem_compl.1 hγ) (e ▸ hβ)
  simp [this]

theorem complement_weight_sum_insert {S : Finset (tree_node_tree_pullback_submodule dep)} {β : tree_node_tree_pullback_submodule dep} (hβ : β ∉ S)
    (t : tree_node_tree_pullback_submodule dep → ℕ) : complement_weight_sum_idempotent_and_weight_bounds wt (insert β S) t = complement_weight_sum_idempotent_and_weight_bounds wt S t - t β • wt β := by
  rw [complement_weight_sum_idempotent_and_weight_bounds, complement_weight_sum_idempotent_and_weight_bounds, Finset.compl_insert, Finset.sum_erase_eq_sub (Finset.mem_compl.2 hβ)]

theorem complement_weight_sum_add_finsupp {S : Finset (tree_node_tree_pullback_submodule dep)} (s : grid_index_type dep)
    (hs : ∀ γ ∈ s.support, γ ∉ S) (t : tree_node_tree_pullback_submodule dep → ℕ) :
    complement_weight_sum_idempotent_and_weight_bounds wt S (t + s) = complement_weight_sum_idempotent_and_weight_bounds wt S t + Finsupp.weight wt s := by
  rw [Finsupp.weight_eq_sum, complement_weight_sum_idempotent_and_weight_bounds, complement_weight_sum_idempotent_and_weight_bounds]
  rw [← Finset.sum_subset (Finset.subset_univ Sᶜ) fun γ _ hγ => ?_]
  · rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun γ _ => by simp [add_smul]
  · have : γ ∉ s.support := fun h => hs γ h (by simpa using hγ)
    simp [Finsupp.notMem_support_iff.1 this]
end Weight

end bounded_height_framework.power_of_two_bounds_2.idempotent_and_weight_bounds
