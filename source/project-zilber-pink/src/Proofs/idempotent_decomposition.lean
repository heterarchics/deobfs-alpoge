module

public import Proofs.empty_module_placeholder_3
import Proofs.submodule_matrix_factorization_2
import Proofs.quotient_module_lift

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_4

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

structure orthogonal_idempotent_decomposition_spectral_decomposition_core (M : finite_strict_complete_distance.{0} K) (ι : Type) where
  π : ι →₀ M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra
  idem : ∀ i, π i * π i = π i
  multidim_character_sum : ∀ i i', i ≠ i' → π i * π i' = 0
  total : π.sum (fun _ f => f) = 1

namespace orthogonal_idempotent_decomposition_spectral_decomposition_core
variable {ι : Type} (G : orthogonal_idempotent_decomposition_spectral_decomposition_core M ι)
open Classical in
def probability_x (s : Set ι) : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra := G.π.sum fun i f => if i ∈ s then f else 0
def sub_2 (s : Set ι) : M.Sub Unit := Sub.sub_map_by_endomorphism (G.probability_x s) ⊤
def growth_data_exponential_sum_lattice_energy (S : M.Sub Unit) : Prop := ∀ i, S.sub_map_by_endomorphism (G.π i) ≤ S

open Classical in
private theorem indicator_eq_sum (s : Set ι) : G.probability_x s = ∑ i ∈ G.π.support, if i ∈ s then G.π i else 0 := rfl
open Classical in
private theorem indicator_pi_mul_pi (s : Set ι) (i : ι) : G.probability_x s * G.π i = if i ∈ s then G.π i else 0 := by
  rw [indicator_eq_sum, Finset.sum_mul]
  by_cases hi : i ∈ G.π.support
  · rw [Finset.sum_eq_single i (fun j _ hj => by simp [G.multidim_character_sum j i hj]) (absurd hi)]
    simp [G.idem]
  · simp [Finsupp.notMem_support_iff.1 hi]
theorem singleton_indicator_eq_pi (i : ι) : G.probability_x {i} = G.π i := by
  classical
  simp [orthogonal_idempotent_decomposition_spectral_decomposition_core.probability_x, Finsupp.sum, eq_comm]
theorem applied_to_eigenvector (s s' : Set ι) : G.probability_x s * G.probability_x s' = G.probability_x (s ∩ s') := by
  classical
  rw [indicator_eq_sum G s', Finset.mul_sum, indicator_eq_sum G (s ∩ s')]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_ite, mul_zero, indicator_pi_mul_pi]
  split_ifs <;> simp_all
theorem indicator_univ_2 : G.probability_x Set.univ = 1 := by
  simpa [probability_x] using G.total
theorem indicator_union_disjoint {s s' : Set ι} (h : Disjoint s s') : G.probability_x (s ∪ s') = G.probability_x s + G.probability_x s' := by
  classical
  simp only [indicator_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hs : i ∈ s <;> simp [hs, Set.disjoint_left.1 h]
private theorem indicator_apply_composition (s s' : Set ι) (w : M.tomatroid_structure_entropy_decomposition_determinant_4.W) :
    (G.probability_x s).1 ((G.probability_x s').1 w) = (G.probability_x (s ∩ s')).1 w := by
  rw [← G.applied_to_eigenvector]; rfl
private theorem mem_iff_ev_mem {s : Set ι} {x : Unit → M.tomatroid_structure_entropy_decomposition_determinant_4.W} :
    x ∈ (G.sub_2 s).1 ↔ (G.probability_x s).1 (x ()) = x () := by
  refine ⟨?_, fun h => ⟨x, trivial, funext fun _ => h⟩⟩
  rintro ⟨y, -, rfl⟩
  exact (G.indicator_apply_composition s s _).trans (by rw [Set.inter_self]; rfl)
private theorem indicator_sup_le_of_pi_le {s : Set ι} {A S : M.Sub Unit} (h : ∀ i ∈ s, A.sub_map_by_endomorphism (G.π i) ≤ S) :
    A.sub_map_by_endomorphism (G.probability_x s) ≤ S := by
  classical
  rw [indicator_eq_sum]
  refine Finset.sum_induction _ (fun f => A.sub_map_by_endomorphism f ≤ S)
    (fun f g hf hg => (Sub.sub_map_by_endomorphism_add_le f g A).trans (sup_le hf hg))
    (by simp [Sub.sub_map_by_endomorphism_zero]) fun i _ => ?_
  split_ifs <;> simp_all [Sub.sub_map_by_endomorphism_zero]
private theorem indicator_submodule_singleton (i : ι) : G.sub_2 {i} = Sub.sub_map_by_endomorphism (G.π i) ⊤ := by
  rw [sub_2, G.singleton_indicator_eq_pi]
private theorem indicator_submodule_mul_le (s : Set ι) (f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) (A : M.Sub Unit) :
    A.sub_map_by_endomorphism (G.probability_x s * f) ≤ G.sub_2 s := by
  exact (Sub.sub_map_by_endomorphism_mul _ _ _).trans_le ((Sub.gc_map_comap_algEndo _).monotone_l le_top)
theorem indicator_submodule_mono {s s' : Set ι} (h : ∀ i ∈ s, G.π i ≠ 0 → i ∈ s') : G.sub_2 s ≤ G.sub_2 s' := by
  refine G.indicator_sup_le_of_pi_le fun i hi => ?_
  by_cases h0 : G.π i = 0
  · simp [h0, Sub.sub_map_by_endomorphism_zero]
  · simpa [G.indicator_pi_mul_pi, h i hi h0] using G.indicator_submodule_mul_le s' (G.π i) ⊤
theorem indicator_submodule_univ_top : G.sub_2 Set.univ = ⊤ := by
  rw [sub_2, indicator_univ_2, Sub.sub_map_by_endomorphism_one]
theorem indicator_submodule_empty_bot : G.sub_2 ∅ = ⊥ := by
  simp [sub_2, probability_x, Finsupp.sum, Sub.sub_map_by_endomorphism_zero]
theorem indicator_submodule_inter (s s' : Set ι) : G.sub_2 (s ∩ s') = G.sub_2 s ⊓ G.sub_2 s' := by
  refine le_antisymm (le_inf (G.indicator_submodule_mono fun i hi _ => hi.1) (G.indicator_submodule_mono fun i hi _ => hi.2))
    fun x ⟨h₁, h₂⟩ => G.mem_iff_ev_mem.2 ?_
  rw [← G.indicator_apply_composition, G.mem_iff_ev_mem.1 h₂, G.mem_iff_ev_mem.1 h₁]
theorem tag_submodule_bounded_by_filtration {s : Set ι} {S : M.Sub Unit} (h : ∀ i ∈ s, G.sub_2 {i} ≤ S) : G.sub_2 s ≤ S := by
  exact G.indicator_sup_le_of_pi_le fun i hi => (G.indicator_submodule_singleton i).symm.trans_le (h i hi)
theorem seminorm_sub_le_add {s : Set ι} {S : M.Sub Unit} {f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra}
    (h : ∀ i ∈ s, (G.sub_2 {i}).sub_map_by_endomorphism f ≤ S) :
    (G.sub_2 s).sub_map_by_endomorphism f ≤ S := by
  exact (Sub.gc_map_comap_algEndo f).l_le (G.tag_submodule_bounded_by_filtration fun i hi => (Sub.gc_map_comap_algEndo f).le_u (h i hi))
theorem indicator_submodule_annihilator_map {f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} {φ : ι → ι}
    (h : ∀ i, f * G.π i = G.π (φ i) * f * G.π i)
    (s : Set ι) : (G.sub_2 s).sub_map_by_endomorphism f ≤ G.sub_2 (φ '' s) := by
  refine G.seminorm_sub_le_add fun i hi => ?_
  rw [G.indicator_submodule_singleton, ← Sub.sub_map_by_endomorphism_mul, h, ← G.singleton_indicator_eq_pi (φ i), mul_assoc]
  exact (G.indicator_submodule_mul_le _ _ _).trans (G.indicator_submodule_mono fun j hj _ => ⟨i, hi, hj.symm⟩)
theorem target_is_finite_gen {f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} {φ : ι → ι} (h : ∀ i, f * G.π i = G.π (φ i) * f) :
    G.growth_data_exponential_sum_lattice_energy (Sub.sub_comap_by_endomorphism f ⊥) := by
  refine fun i => (Sub.gc_map_comap_algEndo f).le_u ?_
  rw [← Sub.sub_map_by_endomorphism_mul, h, Sub.sub_map_by_endomorphism_mul, le_bot_iff.1 ((Sub.gc_map_comap_algEndo f).l_u_le ⊥)]
  exact (Sub.gc_map_comap_algEndo _).l_bot.le
private theorem growth_data_exponential_sum_lattice_energy.invariant_subspace_distributes_over_disjoint_union {G : orthogonal_idempotent_decomposition_spectral_decomposition_core M ι} {S : M.Sub Unit} (h : G.growth_data_exponential_sum_lattice_energy S) {s s' : Set ι}
    (hs : Disjoint s s') : S ⊓ G.sub_2 (s ∪ s') = S ⊓ G.sub_2 s ⊔ S ⊓ G.sub_2 s' := by
  refine le_antisymm (fun x ⟨hS, hu⟩ => ?_)
    (sup_le (inf_le_inf_left _ (G.indicator_submodule_mono fun i hi _ => .inl hi))
    (inf_le_inf_left _ (G.indicator_submodule_mono fun i hi _ => .inr hi)))
  have part t : (fun _ => (G.probability_x t).1 (x ())) ∈ (S ⊓ G.sub_2 t).1 :=
    ⟨G.indicator_sup_le_of_pi_le (fun i _ => h i) ⟨x, hS, rfl⟩, (Sub.gc_map_comap_algEndo _).monotone_l le_top ⟨x, hS, rfl⟩⟩
  convert Submodule.add_mem_sup (part s) (part s') using 1
  exact funext fun _ => (G.mem_iff_ev_mem.1 hu).symm.trans (congrArg (fun f => f.1 (x ())) (G.indicator_union_disjoint hs))
private theorem growth_data_exponential_sum_lattice_energy.invariant_subspace_dim_add_disjoint {G : orthogonal_idempotent_decomposition_spectral_decomposition_core M ι} {S : M.Sub Unit} (h : G.growth_data_exponential_sum_lattice_energy S) {s s' : Set ι}
    (hs : Disjoint s s') : theta_log_map (S ⊓ G.sub_2 (s ∪ s')) = theta_log_map (S ⊓ G.sub_2 s) + theta_log_map (S ⊓ G.sub_2 s') := by
  have e : G.sub_2 s ⊓ G.sub_2 s' = ⊥ := by rw [← G.indicator_submodule_inter, hs.inter_eq, G.indicator_submodule_empty_bot]
  rw [h.invariant_subspace_distributes_over_disjoint_union hs, ← rank_modular_law_matroid_filtration_valuation,
    le_bot_iff.1 ((inf_le_inf inf_le_right inf_le_right).trans e.le), rank_bot_zero, add_zero]
theorem growth_data_exponential_sum_lattice_energy.invariant_subspace_dim_finite_pairwise_disjoint {G : orthogonal_idempotent_decomposition_spectral_decomposition_core M ι} {S : M.Sub Unit} (h : G.growth_data_exponential_sum_lattice_energy S) {κ : Type} (t : Finset κ)
    (s : κ → Set ι) (hs : (t : Set κ).PairwiseDisjoint s) :
    theta_log_map (S ⊓ G.sub_2 (⋃ k ∈ t, s k)) = ∑ k ∈ t, theta_log_map (S ⊓ G.sub_2 (s k)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [G.indicator_submodule_empty_bot, rank_bot_zero]
  | insert k t hk ih =>
    rw [Finset.sum_insert hk, Finset.set_biUnion_insert, h.invariant_subspace_dim_add_disjoint, ih (hs.subset (by simp))]
    exact Set.disjoint_iUnion₂_right.2 fun j hj => hs (by simp) (by simp [hj])
      fun e => hk (e ▸ hj)
end orthogonal_idempotent_decomposition_spectral_decomposition_core

section section_start_13
variable {ι : Type} [Fintype ι]
theorem exists_eval_eq_product (b : Submodule K (ι → K)) (U : M.Sub Unit) : ∃ S : M.Sub ι,
    S.1 = Submodule.span K
      {x | ∃ v ∈ b, ∃ w : M.tomatroid_structure_entropy_decomposition_determinant_4.W, (fun _ : Unit => w) ∈ U.1 ∧ x = fun i => v i • w} := by
  obtain ⟨t, s, h⟩ := quotient_matrix_lift.exists_matrix_factorization_of_submodule b
  exact ⟨_, h.pow_map_equals_submodule_span U⟩
def pair_map_from_product (b : Submodule K (ι → K)) (U : M.Sub Unit) : M.Sub ι := (exists_eval_eq_product b U).choose
private theorem smul_construction_eq_canonical (b : Submodule K (ι → K)) (U : M.Sub Unit) :
    (pair_map_from_product b U).1 = quotient_matrix_lift.submodule_span_from_basis_and_vector b U := by
  exact (exists_eval_eq_product b U).choose_spec
theorem smul_submodule_le_iff_unitary_approximation_setup_3 {b : Submodule K (ι → K)} {U : M.Sub Unit} {S : M.Sub ι} :
    pair_map_from_product b U ≤ S ↔ ∀ v ∈ b, U.vec_single_of_vanishing v ≤ S := by
  show (pair_map_from_product b U).1 ≤ S.1 ↔ _
  rw [smul_construction_eq_canonical, Submodule.span_le]
  constructor
  · intro hS v boolean_component_weight x hx
    obtain ⟨w, hw, rfl⟩ := Sub.mem_smul_map_unit.1 hx
    exact hS ⟨v, boolean_component_weight, w, hw, rfl⟩
  · rintro hS _ ⟨v, boolean_component_weight, w, hw, rfl⟩
    exact hS v boolean_component_weight (Sub.mem_smul_map_unit.2 ⟨w, hw, rfl⟩)
theorem smul_submodule_preserves_sup (b b' : Submodule K (ι → K)) (U : M.Sub Unit) :
    pair_map_from_product (b ⊔ b') U = pair_map_from_product b U ⊔ pair_map_from_product b' U := by
  refine le_antisymm (smul_submodule_le_iff_unitary_approximation_setup_3.2 fun v boolean_component_weight x hx => ?_)
    (sup_le (smul_submodule_le_iff_unitary_approximation_setup_3.2 fun v boolean_component_weight => smul_submodule_le_iff_unitary_approximation_setup_3.1 le_rfl v (Submodule.mem_sup_left boolean_component_weight))
      (smul_submodule_le_iff_unitary_approximation_setup_3.2 fun v boolean_component_weight => smul_submodule_le_iff_unitary_approximation_setup_3.1 le_rfl v (Submodule.mem_sup_right boolean_component_weight)))
  obtain ⟨c, hc, c', hc', rfl⟩ := Submodule.mem_sup.1 boolean_component_weight
  obtain ⟨w, hw, rfl⟩ := Sub.mem_smul_map_unit.1 hx
  simp only [Pi.add_apply, add_smul]
  exact Submodule.add_mem_sup (smul_submodule_le_iff_unitary_approximation_setup_3.1 le_rfl c hc (Sub.mem_smul_map_unit.2 ⟨w, hw, rfl⟩))
    (smul_submodule_le_iff_unitary_approximation_setup_3.1 le_rfl c' hc' (Sub.mem_smul_map_unit.2 ⟨w, hw, rfl⟩))
theorem smul_submodule_preserves_inf (b b' : Submodule K (ι → K)) (U : M.Sub Unit) :
    pair_map_from_product (b ⊓ b') U = pair_map_from_product b U ⊓ pair_map_from_product b' U := by
  ext x
  simp [smul_construction_eq_canonical, quotient_matrix_lift.membership_characterization_submodule_span, forall_and] <;> tauto
theorem det_mul_submodule_span (b : Submodule K (ι → K)) (U : M.Sub Unit) :
    theta_log_map (pair_map_from_product b U) = Module.finrank K b * theta_log_map U := by
  obtain ⟨t, s, h⟩ := quotient_matrix_lift.exists_matrix_factorization_of_submodule b
  exact (congrArg theta_log_map (Subtype.ext ((smul_construction_eq_canonical b U).trans (h.pow_map_equals_submodule_span U).symm))).trans
    (h.dimension_scales_by_rank U)
end section_start_13

section neighborhood_structure
variable {κ : Type} [Fintype κ] {A B : M.Sub κ}
theorem induced_quotient_map_exists (hBA : B ≤ A) (t : Matrix κ κ M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) (hA : A.sub_map_matrix t ≤ A)
    (hB : B.sub_map_matrix t ≤ B) :
    ∃ g : (M.tostrict_complete_distance.e_is_idempotent A B hBA (rel_C_L_finite _ _)).tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra, ∀ x : A.1,
      g.1 (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨matrix_linear_map_algebraic_endomorphism_submodule t x.1, hA ⟨x.1, x.2, rfl⟩⟩ := by
  exact quotient_matrix_lift.induced_quotient_map_exists hBA t hA hB
def dual_pair_subalgebra (b a : M.Sub Unit) : Subalgebra K M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra where
  carrier := {f | a.sub_map_by_endomorphism f ≤ a ∧ b.sub_map_by_endomorphism f ≤ b}
  mul_mem' {f g} hf hg :=
    ⟨(Sub.sub_map_by_endomorphism_mul f g a).trans_le (((Sub.gc_map_comap_algEndo f).monotone_l hg.1).trans hf.1),
    (Sub.sub_map_by_endomorphism_mul f g b).trans_le (((Sub.gc_map_comap_algEndo f).monotone_l hg.2).trans hf.2)⟩
  add_mem' {f g} hf hg := ⟨(Sub.sub_map_by_endomorphism_add_le f g a).trans (sup_le hf.1 hg.1),
    (Sub.sub_map_by_endomorphism_add_le f g b).trans (sup_le hf.2 hg.2)⟩
  algebraMap_mem' r := by
    constructor <;> rintro _ ⟨x, hx, rfl⟩ <;> exact Submodule.smul_mem _ r hx
theorem dual_pair_algebra_map_exists {b a : M.Sub Unit} (h : b ≤ a) :
    ∃ ψ : dual_pair_subalgebra b a →ₐ[K] (M.interval_module b a h).tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra,
      (∀ f (S : M.Sub Unit), S ≤ a →
        (interval_submodule_map h Unit S).sub_map_by_endomorphism (ψ f) = interval_submodule_map h Unit (S.sub_map_by_endomorphism f.1)) ∧
    ∀ f, ψ f = 0 ↔ a.sub_map_by_endomorphism f.1 ≤ b := by
  have ha (f : dual_pair_subalgebra b a) : a.sub_map_by_endomorphism f.1 ≤ a := f.2.1
  choose g hg using fun f : dual_pair_subalgebra b a => quotient_matrix_lift.exists_induced_map h f.1 f.2.1 f.2.2
  have e := quotient_matrix_lift.algebra_map_self_related h (R := K)
  refine ⟨{
      toFun := g
      map_one' := (hg 1).lift_ae_eq_implies_eq (by simpa using e 1) (ha 1)
      map_mul' := fun f f' => (hg _).lift_ae_eq_implies_eq ((hg f).mul (hg f') f'.2.1) (ha _)
      map_zero' := (hg 0).lift_ae_eq_implies_eq (by simpa using e 0) (ha 0)
      map_add' := fun f f' => (hg _).lift_ae_eq_implies_eq ((hg f).add (hg f') f.2.1 f'.2.1) (ha _)
      commutes' := fun r => (hg _).lift_ae_eq_implies_eq (e r) (ha _) },
    fun f S hS => (hg f).induced_map_preserves_submodule f.2.1 hS, fun f => (hg f).g_eq_zero_iff_bound f.2.1⟩
end neighborhood_structure

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
