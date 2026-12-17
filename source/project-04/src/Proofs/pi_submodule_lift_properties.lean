module

public import Proofs.matrix_bundle_homomorphism

@[expose] public section

open Matrix Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.valuation_matrix_order
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub

section prod
variable {I : Type} {M : I → matroid_structure_entropy_decomposition_determinant_2.{0} ℚ} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def pi_submodule_lift_valuation_matrix_order (S : ∀ i, (M i).Sub ι) : (matroid_structure_entropy_decomposition_determinant_2.Sub_prod M).Sub ι :=
  ⟨Submodule.comap (LinearMap.pi fun i => LinearMap.pi fun k =>
      (LinearMap.proj i : (∀ i, (M i).W) →ₗ[ℚ] (M i).W) ∘ₗ LinearMap.proj k) (Submodule.pi Set.univ fun i => (S i).1),
    S, fun _ => ⟨fun h i => h i trivial, fun h i _ => h i⟩⟩

omit [Fintype ι] in
theorem pi_submodule_lift_membership_valuation_matrix_order (S : ∀ i, (M i).Sub ι) (x : ι → ∀ i, (M i).W) :
    x ∈ (pi_submodule_lift_valuation_matrix_order S).1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1 := ⟨fun h i => h i trivial, fun h i _ => h i⟩

omit [Fintype κ] in
theorem matrix_action_commutes_with_projection_valuation_matrix_order_2 (t : Matrix κ ι ℚ) (x : ι → ∀ i, (M i).W) (i : I) :
    (fun k => base_tag_true (∀ i, (M i).W) t x k i) = base_tag_true (M i).W t fun k => x k i := by
  funext k
  simp [mulVec_apply_x]

theorem pi_submodule_lift_bot : pi_submodule_lift_valuation_matrix_order (fun i => (⊥ : (M i).Sub ι)) = ⊥ :=
  le_bot_iff.1 fun x hx => mem_submodule_bot_iff.2 (funext₂ fun k i => congrFun (mem_submodule_bot_iff.1 ((pi_submodule_lift_membership_valuation_matrix_order _ x).1 hx i)) k)

theorem pi_submodule_lift_top : pi_submodule_lift_valuation_matrix_order (fun i => (⊤ : (M i).Sub ι)) = ⊤ :=
  top_le_iff.1 fun x _ => (pi_submodule_lift_membership_valuation_matrix_order _ x).2 fun _ => top_sub_contains_all _

theorem pi_submodule_lift_inf_valuation_matrix_order (S T : ∀ i, (M i).Sub ι) : pi_submodule_lift_valuation_matrix_order (fun i => S i ⊓ T i) = pi_submodule_lift_valuation_matrix_order S ⊓ pi_submodule_lift_valuation_matrix_order T :=
  sub_ext_iff_mem fun x => (pi_submodule_lift_membership_valuation_matrix_order _ x).trans <|
    forall_and.trans (and_congr (pi_submodule_lift_membership_valuation_matrix_order S x).symm (pi_submodule_lift_membership_valuation_matrix_order T x).symm)

theorem pi_submodule_lift_sup_valuation_matrix_order (S T : ∀ i, (M i).Sub ι) : pi_submodule_lift_valuation_matrix_order (fun i => S i ⊔ T i) = pi_submodule_lift_valuation_matrix_order S ⊔ pi_submodule_lift_valuation_matrix_order T := by
  refine sub_ext_iff_mem fun x => (pi_submodule_lift_membership_valuation_matrix_order _ x).trans (Iff.trans ⟨fun h => ?_, ?_⟩ submodule_sup_mem_iff.symm)
  · choose y hy z hz e using fun i => submodule_sup_mem_iff.1 (h i)
    exact ⟨fun k i => y i k, (pi_submodule_lift_membership_valuation_matrix_order _ _).2 hy, fun k i => z i k, (pi_submodule_lift_membership_valuation_matrix_order _ _).2 hz,
      funext₂ fun k i => congrFun (e i) k⟩
  · rintro ⟨y, hy, z, hz, rfl⟩ i
    exact submodule_sup_mem_iff.2 ⟨_, (pi_submodule_lift_membership_valuation_matrix_order _ _).1 hy i, _, (pi_submodule_lift_membership_valuation_matrix_order _ _).1 hz i, rfl⟩

theorem pi_submodule_lift_map (t : Matrix κ ι ℚ) (S : ∀ i, (M i).Sub ι) :
    pi_submodule_lift_valuation_matrix_order (fun i => (S i).map t) = (pi_submodule_lift_valuation_matrix_order S).map t := by
  refine sub_ext_iff_mem fun x => (pi_submodule_lift_membership_valuation_matrix_order _ x).trans ⟨fun h => ?_, ?_⟩
  · choose y hy e using fun i => mem_sub_map.1 (h i)
    exact ⟨fun k i => y i k, (pi_submodule_lift_membership_valuation_matrix_order _ _).2 hy,
      funext₂ fun k i => congrFun ((matrix_action_commutes_with_projection_valuation_matrix_order_2 t (fun k i => y i k) i).trans (e i)) k⟩
  · rintro ⟨y, hy, rfl⟩ i
    exact ⟨_, (pi_submodule_lift_membership_valuation_matrix_order _ _).1 hy i, (matrix_action_commutes_with_projection_valuation_matrix_order_2 t y i).symm⟩

theorem pi_submodule_lift_comap (t : Matrix κ ι ℚ) (S : ∀ i, (M i).Sub κ) :
    pi_submodule_lift_valuation_matrix_order (fun i => (S i).reindex_T t) = (pi_submodule_lift_valuation_matrix_order S).reindex_T t :=
  sub_ext_iff_mem fun x => (pi_submodule_lift_membership_valuation_matrix_order _ x).trans <| Iff.trans
    (forall_congr' fun i => by rw [matrix_action_commutes_with_projection_valuation_matrix_order_2 t x i]; exact mem_sub_comap) (pi_submodule_lift_membership_valuation_matrix_order S (base_tag_true _ t x)).symm

theorem pi_submodule_lift_upper_bound (q : Matrix μ ι ℚ) (U : ι → ∀ i, (M i).Sub Unit) :
    pi_submodule_lift_valuation_matrix_order (fun i => sup_map_matrix q fun j => U j i) = sup_map_matrix q fun j => pi_submodule_lift_valuation_matrix_order (U j) := by
  classical
  unfold sup_map_matrix
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => exact pi_submodule_lift_bot
  | insert j s _ ih =>
    simp only [Finset.sup_insert]
    rw [pi_submodule_lift_sup_valuation_matrix_order, ih]
    exact congrArg (· ⊔ _) (pi_submodule_lift_map _ _)

theorem pi_submodule_lift_lower_bound (p : Matrix κ μ ℚ) (K : κ → ∀ i, (M i).Sub Unit) :
    pi_submodule_lift_valuation_matrix_order (fun i => prodLift_x p fun j => K j i) = prodLift_x p fun j => pi_submodule_lift_valuation_matrix_order (K j) := by
  classical
  unfold prodLift_x
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => exact pi_submodule_lift_top
  | insert j s _ ih =>
    simp only [Finset.inf_insert]
    rw [pi_submodule_lift_inf_valuation_matrix_order, ih]
    exact congrArg (· ⊓ _) (pi_submodule_lift_comap _ _)
end prod

variable {C R : Type} [Preorder C] [Preorder R] (r : norm_structure_indexed_norm_entropy_fiber C R)

theorem ultrafilter_limit_nonempty {I : Type} (𝒰 : Ultrafilter I) (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ⋂ n, s n = ∅)
    (M : I → distance_structure_entropy_decomposition_determinant.{0} ℚ) (U : C → ∀ i, (M i).tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit) (K : R → ∀ i, (M i).tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit)
    (hU : ∀ a a', a ≤ a' → ∀ᶠ i in (𝒰 : Filter I), U a i ≤ U a' i)
    (hK : ∀ b b', b ≤ b' → ∀ᶠ i in (𝒰 : Filter I), K b i ≤ K b' i)
    (hN : ∀ {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (a : ι → C) (b : κ → R)
      (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ), ∀ᶠ i in (𝒰 : Filter I),
        (M i).rel (sup_map_matrix q fun j => U (a j) i) (prodLift_x p fun k => K (b k) i) = r.N b a (p * q)) :
    Nonempty (relation_data_indexed_norm_entropy_fiber r) := by
  obtain ⟨N, φ, -, hφ⟩ := finite_strict_complete_distance.exists_limit_preserving_relations_submodules 𝒰 M hc
  have key : ∀ (ι : Type) [Fintype ι] (S T : ∀ i, (M i).tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) (c : ℝ≥0∞),
      (∀ᶠ i in (𝒰 : Filter I), (M i).rel (S i) (T i) = c) →
        N.rel (φ.app ι (pi_submodule_lift_valuation_matrix_order S)) (φ.app ι (pi_submodule_lift_valuation_matrix_order T)) = c := fun ι _ S T c h =>
    tendsto_nhds_unique (hφ ι S T _ _ (pi_submodule_lift_membership_valuation_matrix_order S) (pi_submodule_lift_membership_valuation_matrix_order T))
      (tendsto_const_nhds.congr' (h.mono fun _ e => e.symm))
  refine ⟨⟨N, fun a => φ.app Unit (pi_submodule_lift_valuation_matrix_order (U a)), fun b => φ.app Unit (pi_submodule_lift_valuation_matrix_order (K b)),
    fun a a' h => N.strict (key _ _ _ _ ((hU a a' h).mono fun i => (M i).rel_eq_zero_of_le_modular_lattice_metric)),
    fun b b' h => N.strict (key _ _ _ _ ((hK b b' h).mono fun i => (M i).rel_eq_zero_of_le_modular_lattice_metric)), fun a b p q => ?_⟩⟩
  have := key _ _ _ _ (hN a b p q)
  rwa [pi_submodule_lift_upper_bound, pi_submodule_lift_lower_bound, hom_app_valuation_matrix_order_2, commute_diagonal_x] at this

def subalgebra_inclusion_ring_hom_intermediate_field_integral_subalgebra (s : Finset C) : s →o C := ⟨Subtype.val, fun _ _ h => h⟩

theorem nonempty_pull_implies_nonempty (h : ∀ (s : Finset C) (t : Finset R), Nonempty (relation_data_indexed_norm_entropy_fiber (r.pull (subalgebra_inclusion_ring_hom_intermediate_field_integral_subalgebra s) (subalgebra_inclusion_ring_hom_intermediate_field_integral_subalgebra t)))) :
    Nonempty (relation_data_indexed_norm_entropy_fiber r) := by
  classical
  let I := Finset C × Finset R × ℕ
  let 𝒰 : Ultrafilter I := Ultrafilter.of atTop
  have h𝒰 : ∀ i₀ : I, ∀ᶠ i in (𝒰 : Filter I), i₀ ≤ i := fun i₀ => Ultrafilter.of_le atTop (eventually_ge_atTop i₀)
  have hC : ∀ a : C, ∀ᶠ i in (𝒰 : Filter I), a ∈ i.1 := fun a =>
    (h𝒰 ({a}, ∅, 0)).mono fun i hi => hi.1 (Finset.mem_singleton_self a)
  have hR : ∀ b : R, ∀ᶠ i in (𝒰 : Filter I), b ∈ i.2.1 := fun b =>
    (h𝒰 (∅, {b}, 0)).mono fun i hi => hi.2.1 (Finset.mem_singleton_self b)
  let ρ : ∀ i : I, relation_data_indexed_norm_entropy_fiber (r.pull (subalgebra_inclusion_ring_hom_intermediate_field_integral_subalgebra i.1) (subalgebra_inclusion_ring_hom_intermediate_field_integral_subalgebra i.2.1)) := fun i => (h i.1 i.2.1).some
  refine ultrafilter_limit_nonempty r 𝒰 ⟨fun n => {i | n ≤ i.2.2}, fun n => ?_, ?_⟩ (fun i => (ρ i).M.todistance_structure_entropy_decomposition_determinant)
    (fun a i => if h : a ∈ i.1 then (ρ i).U ⟨a, h⟩ else ⊥) (fun b i => if h : b ∈ i.2.1 then (ρ i).K ⟨b, h⟩ else ⊤)
    (fun a a' e => ?_) (fun b b' e => ?_) fun a b p q => ?_
  · exact (h𝒰 (∅, ∅, n)).mono fun i hi => hi.2.2
  · exact Set.eq_empty_of_forall_notMem fun i hi => Nat.not_succ_le_self _ (Set.mem_iInter.1 hi (i.2.2 + 1))
  · filter_upwards [hC a, hC a'] with i h h'
    rw [dite_eq_left h, dite_eq_left h']
    exact (ρ i).monotone_map_x e
  · filter_upwards [hR b, hR b'] with i h h'
    rw [dite_eq_left h, dite_eq_left h']
    exact (ρ i).h_monotone_2 e
  · filter_upwards [eventually_all.2 fun j => hC (a j), eventually_all.2 fun k => hR (b k)] with i h h'
    simp only [h, h', dite_eq_left]
    exact (ρ i).rel_eq (fun j => ⟨a j, h j⟩) (fun k => ⟨b k, h' k⟩) p q

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.valuation_matrix_order
