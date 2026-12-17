module

public import Proofs.empty_module_placeholder_5
import Proofs.matrix_submodule_retraction
import Proofs.matrix_quotient_lift

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_2

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

structure orthogonal_idempotent_decomposition_unitary_approximation_setup (M : finite_strict_complete_distance.{0} K) (ι : Type) where
  π : ι →₀ M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra
  idem : ∀ i, π i * π i = π i
  greedy_orthogonal_outside : ∀ i i', i ≠ i' → π i * π i' = 0
  total : π.sum (fun _ f => f) = 1

namespace orthogonal_idempotent_decomposition_unitary_approximation_setup
variable {ι : Type} (G : orthogonal_idempotent_decomposition_unitary_approximation_setup M ι)
open Classical in
def probability_x (s : Set ι) : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra := G.π.sum fun i f => if i ∈ s then f else 0
def sub_2 (s : Set ι) : M.Sub Unit := Sub.map_algEndo (G.probability_x s) ⊤
def filtration_data_structure_module_map_teichmuller (S : M.Sub Unit) : Prop := ∀ i, S.map_algEndo (G.π i) ≤ S

open Classical in
private theorem indicator_eq_sum (s : Set ι) : G.probability_x s = ∑ i ∈ G.π.support, if i ∈ s then G.π i else 0 := rfl
open Classical in
private theorem indicator_mul_pi_indicator_submodule_annihilator (s : Set ι) (i : ι) : G.probability_x s * G.π i = if i ∈ s then G.π i else 0 := by
  rw [indicator_eq_sum, Finset.sum_mul, Finset.sum_eq_single i]
  · rw [ite_mul, G.idem, zero_mul]
  · intro j _ hj
    rw [ite_mul, G.greedy_orthogonal_outside j i hj, zero_mul, ite_self]
  · intro hi
    simp [Finsupp.notMem_support_iff.1 hi]
theorem indicator_singleton_x (i : ι) : G.probability_x {i} = G.π i := by
  rw [indicator_eq_sum, Finset.sum_eq_single i]
  · simp
  · exact fun j _ hj => by simp [hj]
  · exact fun hi => by simp [Finsupp.notMem_support_iff.1 hi]
theorem indicator_mul_inter (s s' : Set ι) : G.probability_x s * G.probability_x s' = G.probability_x (s ∩ s') := by
  rw [G.indicator_eq_sum s', indicator_eq_sum G (s ∩ s'), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ s <;> by_cases h' : i ∈ s' <;> simp [h, h', indicator_mul_pi_indicator_submodule_annihilator]
theorem indicator_univ_2 : G.probability_x Set.univ = 1 := by
  simpa [probability_x] using G.total
theorem indicator_disjoint_union {s s' : Set ι} (h : Disjoint s s') : G.probability_x (s ∪ s') = G.probability_x s + G.probability_x s' := by
  rw [indicator_eq_sum, indicator_eq_sum, indicator_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ s
  · simp [hi, Set.disjoint_left.1 h hi]
  · by_cases hi' : i ∈ s' <;> simp [hi, hi']
private theorem indicator_action_inter (s s' : Set ι) (w : M.tomatroid_structure_entropy_decomposition_determinant_2.W) : (G.probability_x s).1 ((G.probability_x s').1 w) = (G.probability_x (s ∩ s')).1 w :=
  LinearMap.congr_fun (congrArg Subtype.val (G.indicator_mul_inter s s')) w
private theorem mem_sub_eval {s : Set ι} {x : Unit → M.tomatroid_structure_entropy_decomposition_determinant_2.W} : x ∈ (G.sub_2 s).1 ↔ (G.probability_x s).1 (x ()) = x () := by
  refine ⟨?_, fun h => ⟨x, trivial, funext fun _ => h⟩⟩
  rintro ⟨y, -, rfl⟩
  exact (G.indicator_action_inter s s _).trans (by rw [Set.inter_self]; rfl)
private theorem annihilator_indicator_le {s : Set ι} {A S : M.Sub Unit} (h : ∀ i ∈ s, A.map_algEndo (G.π i) ≤ S) :
    A.map_algEndo (G.probability_x s) ≤ S := by
  classical
  rw [indicator_eq_sum]
  refine Finset.sum_induction _ (fun f => A.map_algEndo f ≤ S)
    (fun f g hf hg => (Sub.map_algEndo_add_le f g A).trans (sup_le hf hg)) ((Sub.map_algEndo_zero A).trans_le bot_le)
    fun i _ => ?_
  split_ifs with hi
  · exact h i hi
  · exact (Sub.map_algEndo_zero A).trans_le bot_le
private theorem fixed_points_singleton (i : ι) : G.sub_2 {i} = Sub.map_algEndo (G.π i) ⊤ := by rw [sub_2, indicator_singleton_x]
private theorem annihilator_indicator_mul_le (s : Set ι) (f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) (A : M.Sub Unit) :
    A.map_algEndo (G.probability_x s * f) ≤ G.sub_2 s := (Sub.map_algEndo_mul _ _ A).trans_le ((Sub.gc_map_comap_algEndo _).monotone_l le_top)
theorem fixed_points_monotone {s s' : Set ι} (h : ∀ i ∈ s, G.π i ≠ 0 → i ∈ s') : G.sub_2 s ≤ G.sub_2 s' := by
  refine G.annihilator_indicator_le fun i hi => ?_
  by_cases h₀ : G.π i = 0
  · rw [h₀, Sub.map_algEndo_zero]
    exact bot_le
  · have := G.annihilator_indicator_mul_le s' (G.π i) ⊤
    rwa [indicator_mul_pi_indicator_submodule_annihilator, ite_eq_left (h i hi h₀)] at this
theorem fixed_points_univ : G.sub_2 Set.univ = ⊤ := by rw [sub_2, indicator_univ_2, Sub.map_algEndo_one]
theorem fixed_points_empty : G.sub_2 ∅ = ⊥ := bot_unique (G.annihilator_indicator_le fun _ hi => hi.elim)
theorem fixed_points_inter (s s' : Set ι) : G.sub_2 (s ∩ s') = G.sub_2 s ⊓ G.sub_2 s' := by
  refine le_antisymm (le_inf (G.fixed_points_monotone fun _ hi _ => hi.1) (G.fixed_points_monotone fun _ hi _ => hi.2)) fun x hx => ?_
  rw [mem_sub_eval, ← indicator_action_inter, G.mem_sub_eval.1 hx.2, G.mem_sub_eval.1 hx.1]
theorem norm_sub_le_of_le_padic_norm_bounds_and_embeddings {s : Set ι} {S : M.Sub Unit} (h : ∀ i ∈ s, G.sub_2 {i} ≤ S) : G.sub_2 s ≤ S :=
  G.annihilator_indicator_le fun i hi => G.fixed_points_singleton i ▸ h i hi
theorem sub_map_sub_le {s : Set ι} {S : M.Sub Unit} {f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} (h : ∀ i ∈ s, (G.sub_2 {i}).map_algEndo f ≤ S) :
    (G.sub_2 s).map_algEndo f ≤ S :=
  (Sub.gc_map_comap_algEndo f _ _).2 (G.norm_sub_le_of_le_padic_norm_bounds_and_embeddings fun i hi => (Sub.gc_map_comap_algEndo f _ _).1 (h i hi))
theorem mulLeft_le_supr_image {f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} {φ : ι → ι} (h : ∀ i, f * G.π i = G.π (φ i) * f * G.π i)
    (s : Set ι) : (G.sub_2 s).map_algEndo f ≤ G.sub_2 (φ '' s) := by
  refine G.sub_map_sub_le fun i hi => ?_
  rw [fixed_points_singleton, ← Sub.map_algEndo_mul, h i, mul_assoc, ← G.indicator_singleton_x (φ i)]
  exact (G.annihilator_indicator_mul_le _ _ ⊤).trans (G.fixed_points_monotone fun _ e _ => ⟨i, hi, e.symm⟩)
theorem mulLeft_eq_supr_implies_isMulIndependent {f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} {φ : ι → ι} (h : ∀ i, f * G.π i = G.π (φ i) * f) :
    G.filtration_data_structure_module_map_teichmuller (Sub.comap_algEndo f ⊥) := fun i => by
  rw [← Sub.gc_map_comap_algEndo f, ← Sub.map_algEndo_mul, h i, Sub.map_algEndo_mul]
  exact ((Sub.gc_map_comap_algEndo _).monotone_l ((Sub.gc_map_comap_algEndo f).l_u_le ⊥)).trans (Sub.gc_map_comap_algEndo _).l_bot.le
private theorem filtration_data_structure_module_map_teichmuller.inf_supr_union {G : orthogonal_idempotent_decomposition_unitary_approximation_setup M ι} {S : M.Sub Unit} (h : G.filtration_data_structure_module_map_teichmuller S) {s s' : Set ι}
    (hs : Disjoint s s') : S ⊓ G.sub_2 (s ∪ s') = S ⊓ G.sub_2 s ⊔ S ⊓ G.sub_2 s' := by
  refine le_antisymm (fun x hx => ?_) (sup_le (inf_le_inf_left _ (G.fixed_points_monotone fun _ hi _ => .inl hi))
    (inf_le_inf_left _ (G.fixed_points_monotone fun _ hi _ => .inr hi)))
  have part : ∀ u, (fun k => (G.probability_x u).1 (x k)) ∈ (S ⊓ G.sub_2 u).1 := fun u =>
    ⟨G.annihilator_indicator_le (fun i _ => h i) ⟨x, hx.1, rfl⟩, x, trivial, rfl⟩
  have e := G.mem_sub_eval.1 hx.2
  rw [G.indicator_disjoint_union hs] at e
  exact Submodule.mem_sup.2 ⟨_, part s, _, part s', funext fun _ => e⟩
private theorem filtration_data_structure_module_map_teichmuller.rank_add_of_disjoint {G : orthogonal_idempotent_decomposition_unitary_approximation_setup M ι} {S : M.Sub Unit} (h : G.filtration_data_structure_module_map_teichmuller S) {s s' : Set ι}
    (hs : Disjoint s s') : log_cubed_bound (S ⊓ G.sub_2 (s ∪ s')) = log_cubed_bound (S ⊓ G.sub_2 s) + log_cubed_bound (S ⊓ G.sub_2 s') := by
  rw [← modular_law, ← h.inf_supr_union hs, ← inf_inf_distrib_left, ← fixed_points_inter, hs.inter_eq, fixed_points_empty, inf_bot_eq,
    val_bot_eq_zero_matroid_filtration_valuation, add_zero]
theorem filtration_data_structure_module_map_teichmuller.rank_finset_sum {G : orthogonal_idempotent_decomposition_unitary_approximation_setup M ι} {S : M.Sub Unit} (h : G.filtration_data_structure_module_map_teichmuller S) {κ : Type} (t : Finset κ) (s : κ → Set ι)
    (hs : (t : Set κ).PairwiseDisjoint s) : log_cubed_bound (S ⊓ G.sub_2 (⋃ k ∈ t, s k)) = ∑ k ∈ t, log_cubed_bound (S ⊓ G.sub_2 (s k)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [fixed_points_empty, val_bot_eq_zero_matroid_filtration_valuation]
  | insert k t hk ih =>
    have disjoint_spans_preserved : Disjoint (s k) (⋃ j ∈ t, s j) := Set.disjoint_iUnion₂_right.2 fun j hj =>
      hs (by simp) (by simp [hj]) (ne_of_mem_of_not_mem hj hk).symm
    rw [Finset.set_biUnion_insert, h.rank_add_of_disjoint disjoint_spans_preserved, Finset.sum_insert hk, ih (hs.subset (by simp))]
end orthogonal_idempotent_decomposition_unitary_approximation_setup

section section_start_6
variable {ι : Type} [Fintype ι]
theorem exists_submodule_span_smul (b : Submodule K (ι → K)) (U : M.Sub Unit) : ∃ S : M.Sub ι,
    S.1 = Submodule.span K {x | ∃ v ∈ b, ∃ w : M.tomatroid_structure_entropy_decomposition_determinant_2.W, (fun _ : Unit => w) ∈ U.1 ∧ x = fun i => v i • w} :=
  let ⟨_, _, h⟩ := quotient_matrix_lift.algebraic_power_basis_exists b
  ⟨_, h.retraction_maps_power_to_span_submodule U⟩
def rel_prod_x (b : Submodule K (ι → K)) (U : M.Sub Unit) : M.Sub ι := (exists_submodule_span_smul b U).choose
private theorem smul_submodule_carrier (b : Submodule K (ι → K)) (U : M.Sub Unit) : (rel_prod_x b U).1 = quotient_matrix_lift.span_module_up_to_degree b U :=
  (exists_submodule_span_smul b U).choose_spec
theorem smul_submodule_le_iff_unitary_approximation_setup_2 {b : Submodule K (ι → K)} {U : M.Sub Unit} {S : M.Sub ι} :
    rel_prod_x b U ≤ S ↔ ∀ v ∈ b, U.Sub_scaled v ≤ S := by
  rw [Sub.le_iff_forall_b_le, smul_submodule_carrier, Submodule.span_le]
  exact ⟨fun h v boolean_component_weight x hx => h ⟨v, boolean_component_weight, Sub.mem_vector_image_iff.1 hx⟩, fun h x ⟨v, boolean_component_weight, hx⟩ => h v boolean_component_weight (Sub.mem_vector_image_iff.2 hx)⟩
theorem smul_submodule_sup (b b' : Submodule K (ι → K)) (U : M.Sub Unit) : rel_prod_x (b ⊔ b') U = rel_prod_x b U ⊔ rel_prod_x b' U := by
  refine le_antisymm (smul_submodule_le_iff_unitary_approximation_setup_2.2 fun v boolean_component_weight x hx => ?_) (sup_le
    (smul_submodule_le_iff_unitary_approximation_setup_2.2 fun v boolean_component_weight => smul_submodule_le_iff_unitary_approximation_setup_2.1 le_rfl v (Submodule.mem_sup_left boolean_component_weight))
    (smul_submodule_le_iff_unitary_approximation_setup_2.2 fun v boolean_component_weight => smul_submodule_le_iff_unitary_approximation_setup_2.1 le_rfl v (Submodule.mem_sup_right boolean_component_weight)))
  obtain ⟨c, hc, c', hc', rfl⟩ := Submodule.mem_sup.1 boolean_component_weight
  obtain ⟨w, hw, rfl⟩ := Sub.mem_vector_image_iff.1 hx
  exact Submodule.mem_sup.2 ⟨_, smul_submodule_le_iff_unitary_approximation_setup_2.1 le_rfl c hc (Sub.mem_vector_image_iff.2 ⟨w, hw, rfl⟩),
    _, smul_submodule_le_iff_unitary_approximation_setup_2.1 le_rfl c' hc' (Sub.mem_vector_image_iff.2 ⟨w, hw, rfl⟩), funext fun i => (add_smul _ _ _).symm⟩
theorem smul_submodule_inf (b b' : Submodule K (ι → K)) (U : M.Sub Unit) : rel_prod_x (b ⊓ b') U = rel_prod_x b U ⊓ rel_prod_x b' U :=
  Sub.ext fun x => by
    simp only [Sub.submodule_inf_carrier, Submodule.mem_inf, smul_submodule_carrier, quotient_matrix_lift.weak_product_topology_membership, forall_and]
    exact and_and_left
theorem smul_submodule_rank (b : Submodule K (ι → K)) (U : M.Sub Unit) : log_cubed_bound (rel_prod_x b U) = Module.finrank K b * log_cubed_bound U := by
  obtain ⟨t, s, h⟩ := quotient_matrix_lift.algebraic_power_basis_exists b
  rw [← h.retraction_preserves_rank_up_to_factor U]
  exact congrArg log_cubed_bound (Subtype.ext ((smul_submodule_carrier b U).trans (h.retraction_maps_power_to_span_submodule U).symm))
end section_start_6

section degree_bound_structure
variable {κ : Type} [Fintype κ] {A B : M.Sub κ}
theorem quotient_module_map_of_matrix (hBA : B ≤ A) (t : Matrix κ κ M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) (hA : A.sub_matrix_map t ≤ A) (hB : B.sub_matrix_map t ≤ B) :
    ∃ g : (M.tostrict_complete_distance.c_smul_formula A B hBA (rank_relation_finite _ _)).tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra, ∀ x : A.1,
      g.1 (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨matrix_linear_map_algebraic_endomorphism_submodule t x.1, hA ⟨x.1, x.2, rfl⟩⟩ :=
  quotient_matrix_lift.quotient_module_map_of_matrix hBA t hA hB
def stabilizer_subalgebra_unitary_approximation_setup (b a : M.Sub Unit) : Subalgebra K M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra where
  carrier := {f | a.map_algEndo f ≤ a ∧ b.map_algEndo f ≤ b}
  mul_mem' {f g} hf hg := ⟨(Sub.map_algEndo_mul f g a).trans_le (((Sub.gc_map_comap_algEndo f).monotone_l hg.1).trans hf.1),
    (Sub.map_algEndo_mul f g b).trans_le (((Sub.gc_map_comap_algEndo f).monotone_l hg.2).trans hf.2)⟩
  add_mem' {f g} hf hg := ⟨(Sub.map_algEndo_add_le f g a).trans (sup_le hf.1 hg.1),
    (Sub.map_algEndo_add_le f g b).trans (sup_le hf.2 hg.2)⟩
  algebraMap_mem' r := by
    constructor <;> rintro _ ⟨x, hx, rfl⟩ <;> exact Submodule.smul_mem _ r hx
theorem alg_hom_extension_from_sublattice {b a : M.Sub Unit} (h : b ≤ a) : ∃ ψ : stabilizer_subalgebra_unitary_approximation_setup b a →ₐ[K] (M.quotient_module_matroid_filtration_valuation b a h).tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra,
    (∀ f (S : M.Sub Unit), S ≤ a → (quotient_subspace_map h Unit S).map_algEndo (ψ f) = quotient_subspace_map h Unit (S.map_algEndo f.1)) ∧
    ∀ f, ψ f = 0 ↔ a.map_algEndo f.1 ≤ b := by
  choose g hg using fun f : stabilizer_subalgebra_unitary_approximation_setup b a => quotient_matrix_lift.lift_exists_quotient_matrix_lift h f.1 f.2.1 f.2.2
  have scalar : ∀ r, g (algebraMap K _ r) = algebraMap K _ r := fun r =>
    (hg _).unique_2 (quotient_matrix_lift.lift_algebra_map_compat_quotient_matrix_lift h r) (algebraMap K (stabilizer_subalgebra_unitary_approximation_setup b a) r).2.1
  exact ⟨{ toFun := g
           map_one' := by simpa using scalar 1
           map_zero' := by simpa using scalar 0
           map_mul' f f' := (hg _).unique_2 ((hg f).mul (hg f') f'.2.1) (f * f').2.1
           map_add' f f' := (hg _).unique_2 ((hg f).add (hg f') f.2.1 f'.2.1) (f + f').2.1
           commutes' := scalar },
    fun f _ hS => (hg f).lift_comap_eq f.2.1 hS, fun f => (hg f).lift_eq_zero_iff f.2.1⟩
end degree_bound_structure

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
