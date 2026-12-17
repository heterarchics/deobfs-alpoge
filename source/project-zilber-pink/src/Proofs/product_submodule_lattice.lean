module

public import Proofs.matrix_span_homomorphism

@[expose] public section

open Matrix Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.valuation_matrix_order
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub

section prod
variable {I : Type} {M : I → matroid_structure_entropy_decomposition_determinant_4.{0} ℚ} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def submodule_pi_lift_valuation_matrix_order (S : ∀ i, (M i).Sub ι) : (matroid_structure_entropy_decomposition_determinant_4.iInf_mem_x M).Sub ι :=
  ⟨Submodule.comap (LinearMap.pi fun i => LinearMap.pi fun k =>
      (LinearMap.proj i : (∀ i, (M i).W) →ₗ[ℚ] (M i).W) ∘ₗ LinearMap.proj k)
      (Submodule.pi Set.univ fun i => (S i).1),
    S, fun _ => ⟨fun h i => h i trivial, fun h i _ => h i⟩⟩

omit [Fintype ι] in
theorem product_sub_mem_iff (S : ∀ i, (M i).Sub ι) (x : ι → ∀ i, (M i).W) :
    x ∈ (submodule_pi_lift_valuation_matrix_order S).1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1 :=
  ⟨fun h i => h i trivial, fun h i _ => h i⟩

omit [Fintype κ] in
theorem matrix_action_commutes_with_projection_valuation_matrix_order_3 (t : Matrix κ ι ℚ) (x : ι → ∀ i, (M i).W) (i : I) :
    (fun k => multiplicative_action_instance (∀ i, (M i).W) t x k i) = multiplicative_action_instance (M i).W t fun k => x k i := by
  funext k; simp [multiplicative_action_instance, Finset.sum_apply]

theorem product_sub_bot : submodule_pi_lift_valuation_matrix_order (fun i => (⊥ : (M i).Sub ι)) = ⊥ :=
  sub_ext_submodule_lattice_operations fun x => (product_sub_mem_iff _ x).trans <| by
    simp [funext_iff, forall_comm (α := I)]
    exact ⟨fun h k => funext (h k), fun h k i => congrFun (h k) i⟩

theorem product_sub_top : submodule_pi_lift_valuation_matrix_order (fun i => (⊤ : (M i).Sub ι)) = ⊤ :=
  sub_ext_submodule_lattice_operations fun x => (product_sub_mem_iff _ x).trans (by simp)

theorem product_sub_inf (S T : ∀ i, (M i).Sub ι) :
    submodule_pi_lift_valuation_matrix_order (fun i => S i ⊓ T i) = submodule_pi_lift_valuation_matrix_order S ⊓ submodule_pi_lift_valuation_matrix_order T :=
  sub_ext_submodule_lattice_operations fun x => (product_sub_mem_iff _ x).trans <| by
    simp [forall_and]; exact (and_congr (product_sub_mem_iff S x) (product_sub_mem_iff T x)).symm

theorem product_sub_sup (S T : ∀ i, (M i).Sub ι) :
    submodule_pi_lift_valuation_matrix_order (fun i => S i ⊔ T i) = submodule_pi_lift_valuation_matrix_order S ⊔ submodule_pi_lift_valuation_matrix_order T := by
  refine sub_ext_submodule_lattice_operations fun x => (product_sub_mem_iff _ x).trans ?_
  simp only [submodule_sup_carrier, Submodule.mem_sup]
  constructor
  · intro h; choose y hy z hz e using h
    exact ⟨fun k i => y i k, (product_sub_mem_iff S _).2 hy, fun k i => z i k, (product_sub_mem_iff T _).2 hz,
      funext fun k => funext fun i => congrFun (e i) k⟩
  · rintro ⟨y, hy, z, hz, rfl⟩ i
    exact ⟨_, (product_sub_mem_iff S y).1 hy i, _, (product_sub_mem_iff T z).1 hz i, rfl⟩

theorem product_sub_map (t : Matrix κ ι ℚ) (S : ∀ i, (M i).Sub ι) :
    submodule_pi_lift_valuation_matrix_order (fun i => (S i).map t) = (submodule_pi_lift_valuation_matrix_order S).map t := by
  refine sub_ext_submodule_lattice_operations fun x => (product_sub_mem_iff _ x).trans ?_
  simp only [sub_map_coe, Submodule.mem_map]
  constructor
  · intro h; choose y hy e using h
    refine ⟨fun k i => y i k, (product_sub_mem_iff S _).2 hy, funext fun k => funext fun i => ?_⟩
    exact (congrFun (matrix_action_commutes_with_projection_valuation_matrix_order_3 t (fun k i => y i k) i) k).trans (congrFun (e i) k)
  · rintro ⟨y, hy, rfl⟩ i
    exact ⟨_, (product_sub_mem_iff S y).1 hy i, (matrix_action_commutes_with_projection_valuation_matrix_order_3 t y i).symm⟩

theorem product_sub_comap (t : Matrix κ ι ℚ) (S : ∀ i, (M i).Sub κ) :
    submodule_pi_lift_valuation_matrix_order (fun i => (S i).preimage_2 t) = (submodule_pi_lift_valuation_matrix_order S).preimage_2 t :=
  sub_ext_submodule_lattice_operations fun x => (product_sub_mem_iff _ x).trans <| Iff.symm <| (product_sub_mem_iff S _).trans <|
    forall_congr' fun i => by
      rw [show (fun k => multiplicative_action_instance (matroid_structure_entropy_decomposition_determinant_4.iInf_mem_x M).W t x k i) = _ from matrix_action_commutes_with_projection_valuation_matrix_order_3 t x i]; rfl

private theorem product_sub_finset_sup {J : Type} (s : Finset J) (F : J → ∀ i, (M i).Sub ι) :
    submodule_pi_lift_valuation_matrix_order (fun i => s.sup fun j => F j i) = s.sup fun j => submodule_pi_lift_valuation_matrix_order (F j) := by
  induction s using Finset.cons_induction with
  | empty => exact product_sub_bot
  | cons a s _ ih => simp only [Finset.sup_cons]; rw [product_sub_sup, ih]

private theorem product_sub_finset_inf {J : Type} (s : Finset J) (F : J → ∀ i, (M i).Sub ι) :
    submodule_pi_lift_valuation_matrix_order (fun i => s.inf fun j => F j i) = s.inf fun j => submodule_pi_lift_valuation_matrix_order (F j) := by
  induction s using Finset.cons_induction with
  | empty => exact product_sub_top
  | cons a s _ ih => simp only [Finset.inf_cons]; rw [product_sub_inf, ih]

theorem product_sub_prequotient (q : Matrix μ ι ℚ) (U : ι → ∀ i, (M i).Sub Unit) :
    submodule_pi_lift_valuation_matrix_order (fun i => growth_from_cols q fun j => U j i) = growth_from_cols q fun j => submodule_pi_lift_valuation_matrix_order (U j) :=
  (product_sub_finset_sup _ _).trans (congrArg _ (funext fun _ => product_sub_map _ _))

theorem product_sub_postquotient (p : Matrix κ μ ℚ) (K : κ → ∀ i, (M i).Sub Unit) :
    submodule_pi_lift_valuation_matrix_order (fun i => row_at_label p fun j => K j i) = row_at_label p fun j => submodule_pi_lift_valuation_matrix_order (K j) :=
  (product_sub_finset_inf _ _).trans (congrArg _ (funext fun _ => product_sub_comap _ _))
end prod

variable {C R : Type} [Preorder C] [Preorder R] (r : matrix_norm_structure_indexed_norm_entropy_fiber C R)

theorem ultrafilter_realization_exists {I : Type} (𝒰 : Ultrafilter I)
    (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ⋂ n, s n = ∅)
    (M : I → distance_structure_entropy_decomposition_determinant.{0} ℚ) (U : C → ∀ i, (M i).tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit) (K : R → ∀ i, (M i).tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit)
    (hU : ∀ a a', a ≤ a' → ∀ᶠ i in (𝒰 : Filter I), U a i ≤ U a' i)
    (hK : ∀ b b', b ≤ b' → ∀ᶠ i in (𝒰 : Filter I), K b i ≤ K b' i)
    (hN : ∀ {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (a : ι → C) (b : κ → R)
      (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ), ∀ᶠ i in (𝒰 : Filter I),
        (M i).rel (growth_from_cols q fun j => U (a j) i) (row_at_label p fun k => K (b k) i) = r.N b a (p * q)) :
    Nonempty (relation_data_indexed_norm_entropy_fiber r) := by
  obtain ⟨N, φ, -, hφ⟩ := finite_strict_complete_distance.nonprincipal_ultraproduct_surjective_rel_tendsto_general 𝒰 M hc
  have lim {ι : Type} [Fintype ι] (S T : ∀ i, (M i).tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) (v : ℝ≥0∞)
      (h : ∀ᶠ i in (𝒰 : Filter I), (M i).rel (S i) (T i) = v) :
      N.rel (φ.app ι (submodule_pi_lift_valuation_matrix_order S)) (φ.app ι (submodule_pi_lift_valuation_matrix_order T)) = v :=
    tendsto_nhds_unique (hφ ι S T _ _ (product_sub_mem_iff S) (product_sub_mem_iff T))
      (tendsto_const_nhds.congr' (h.mono fun _ e => e.symm))
  refine ⟨⟨N, fun a => φ.app Unit (submodule_pi_lift_valuation_matrix_order (U a)), fun b => φ.app Unit (submodule_pi_lift_valuation_matrix_order (K b)),
    fun a a' e => N.strict (lim _ _ 0 ((hU a a' e).mono fun _ => (M _).rel_zero_of_le)),
    fun b b' e => N.strict (lim _ _ 0 ((hK b b' e).mono fun _ => (M _).rel_zero_of_le)),
    fun a b p q => ?_⟩⟩
  exact (congrArg₂ N.rel (by rw [product_sub_prequotient, hom_app_span]; rfl)
    (by rw [product_sub_postquotient, hom_app_span_mul]; rfl)).trans (lim _ _ _ (hN a b p q))

def hom_to_matroid (s : Finset C) : s →o C := ⟨Subtype.val, fun _ _ h => h⟩

theorem realization_from_finite_pullbacks
    (h : ∀ (s : Finset C) (t : Finset R), Nonempty (relation_data_indexed_norm_entropy_fiber (r.pull (hom_to_matroid s) (hom_to_matroid t)))) :
    Nonempty (relation_data_indexed_norm_entropy_fiber r) := by
  classical
  let ρ := fun i : Finset C × Finset R × ℕ => (h i.1 i.2.1).some
  let 𝒰 := Ultrafilter.of (atTop : Filter (Finset C × Finset R × ℕ))
  have ev (x : Finset C × Finset R × ℕ) : ∀ᶠ i in (𝒰 : Filter _), x ≤ i :=
    Ultrafilter.of_le _ (eventually_ge_atTop x)
  refine ultrafilter_realization_exists r 𝒰 ⟨fun n => {i | n ≤ i.2.2}, fun n => (ev (∅, ∅, n)).mono
      fun _ e => e.2.2, Set.eq_empty_of_forall_notMem fun i hi => by
        simpa using Set.mem_iInter.1 hi (i.2.2 + 1)⟩ (fun i => (ρ i).M.todistance_structure_entropy_decomposition_determinant)
    (fun a i => if ha : a ∈ i.1 then (ρ i).U ⟨a, ha⟩ else ⊥)
    (fun b i => if hb : b ∈ i.2.1 then (ρ i).K ⟨b, hb⟩ else ⊤) (fun a a' e => ?_) (fun b b' e => ?_)
    fun a b p q => ?_
  · filter_upwards [ev ({a, a'}, ∅, 0)] with i hi
    simp only [hi.1 (by simp : a ∈ _), hi.1 (by simp : a' ∈ _), ↓reduceDIte]
    exact (ρ i).monotone_map_2 e
  · filter_upwards [ev (∅, {b, b'}, 0)] with i hi
    simp only [hi.2.1 (by simp : b ∈ _), hi.2.1 (by simp : b' ∈ _), ↓reduceDIte]
    exact (ρ i).h_monotone_3 e
  · filter_upwards [ev (Finset.univ.image a, Finset.univ.image b, 0)] with i hi
    have ha j : a j ∈ i.1 := hi.1 (by simp)
    have hb k : b k ∈ i.2.1 := hi.2.1 (by simp)
    simp only [ha, hb, ↓reduceDIte]
    exact (ρ i).rel_eq (fun j => ⟨a j, ha j⟩) (fun k => ⟨b k, hb k⟩) p q

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.valuation_matrix_order
