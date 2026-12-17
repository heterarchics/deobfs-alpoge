module

public import Proofs.submodule_lattice_operations_2
import Proofs.graph_submodule_properties
import Proofs.submodule_comap_map_laws

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace matroid_structure_entropy_decomposition_determinant_4
variable {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_4.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
def graph_of_linear_map_algebraic_endomorphism_submodule (M : matroid_structure_entropy_decomposition_determinant_4.{u} R) (f : M.W →ₗ[R] M.W) : Prop :=
  ∃ Γ ∈ M.D (Unit ⊕ Unit), ∀ x, x ∈ Γ ↔ x (.inr ()) = f (x (.inl ()))
private theorem is_algebraic_iff_exists {f : M.W →ₗ[R] M.W} : M.graph_of_linear_map_algebraic_endomorphism_submodule f ↔ ∃ Γ, submodule_constructions.graph_of_linear_map_submodule_constructions_3 Γ f :=
  ⟨fun ⟨Γ, hΓ, h⟩ => ⟨⟨Γ, hΓ⟩, h⟩, fun ⟨Γ, h⟩ => ⟨Γ.1, Γ.2, h⟩⟩
theorem graph_of_linear_map_algebraic_endomorphism_submodule.mul {f g : Module.End R M.W} (hf : M.graph_of_linear_map_algebraic_endomorphism_submodule f) (hg : M.graph_of_linear_map_algebraic_endomorphism_submodule g) : M.graph_of_linear_map_algebraic_endomorphism_submodule (f * g) :=
  (is_algebraic_iff_exists.1 hf).elim fun _ hΓ => (is_algebraic_iff_exists.1 hg).elim fun _ hΔ => is_algebraic_iff_exists.2 ⟨_, hΓ.mul hΔ⟩
theorem graph_of_linear_map_algebraic_endomorphism_submodule.add {f g : Module.End R M.W} (hf : M.graph_of_linear_map_algebraic_endomorphism_submodule f) (hg : M.graph_of_linear_map_algebraic_endomorphism_submodule g) : M.graph_of_linear_map_algebraic_endomorphism_submodule (f + g) :=
  (is_algebraic_iff_exists.1 hf).elim fun _ hΓ => (is_algebraic_iff_exists.1 hg).elim fun _ hΔ => is_algebraic_iff_exists.2 ⟨_, hΓ.add hΔ⟩
theorem scalar_endomorphism_has_property (r : R) : M.graph_of_linear_map_algebraic_endomorphism_submodule (algebraMap R (Module.End R M.W) r) :=
  is_algebraic_iff_exists.2 ⟨_, submodule_constructions.scalar_endomorphism_is_graph (M := M) r⟩
def algEndoSubalgebra (M : matroid_structure_entropy_decomposition_determinant_4.{u} R) : Subalgebra R (Module.End R M.W) where
  carrier := {f | M.graph_of_linear_map_algebraic_endomorphism_submodule f}
  mul_mem' := graph_of_linear_map_algebraic_endomorphism_submodule.mul
  add_mem' := graph_of_linear_map_algebraic_endomorphism_submodule.add
  algebraMap_mem' := scalar_endomorphism_has_property
def section_agrees_on_neighborhood (f : M.algEndoSubalgebra) : M.Sub (Unit ⊕ Unit) := ⟨f.2.choose, f.2.choose_spec.1⟩
theorem mem_affine_chart_iff {f : M.algEndoSubalgebra} {x} : x ∈ (section_agrees_on_neighborhood f).1 ↔ x (.inr ()) = f.1 (x (.inl ())) :=
  f.2.choose_spec.2 x
private theorem graph_satisfies_condition (f : M.algEndoSubalgebra) : submodule_constructions.graph_of_linear_map_submodule_constructions_3 (section_agrees_on_neighborhood f) f.1 :=
  fun _ => mem_affine_chart_iff
theorem mapped_submodule_in_family (f : M.algEndoSubalgebra) (A : M.Sub ι) : A.1.map (LinearMap.compLeft f.1 ι) ∈ M.D ι :=
  submodule_constructions.left_factor_carrier_map (graph_satisfies_condition f).unit_sub_iff_linear_relation A ▸ (submodule_constructions.left_factor_of_graph _ A).2
def Sub.sub_map_by_endomorphism (f : M.algEndoSubalgebra) (A : M.Sub ι) : M.Sub ι :=
  ⟨A.1.map (LinearMap.compLeft f.1 ι), mapped_submodule_in_family f A⟩
theorem comap_by_endomorphism_is_submodule (f : M.algEndoSubalgebra) (A : M.Sub ι) :
    A.1.comap (LinearMap.compLeft f.1 ι) ∈ M.D ι :=
  submodule_constructions.right_factor_carrier_comap (graph_satisfies_condition f).unit_sub_iff_linear_relation A ▸ (submodule_constructions.right_factor_of_graph _ A).2
def Sub.sub_comap_by_endomorphism (f : M.algEndoSubalgebra) (A : M.Sub ι) : M.Sub ι :=
  ⟨A.1.comap (LinearMap.compLeft f.1 ι), comap_by_endomorphism_is_submodule f A⟩
theorem Sub.mem_map_algEndo {f : M.algEndoSubalgebra} {A : M.Sub ι} {y} :
    y ∈ (A.sub_map_by_endomorphism f).1 ↔ ∃ x ∈ A.1, (fun i => f.1 (x i)) = y := Iff.rfl
theorem Sub.mem_comap_algEndo {f : M.algEndoSubalgebra} {A : M.Sub ι} {x} :
    x ∈ (A.sub_comap_by_endomorphism f).1 ↔ (fun i => f.1 (x i)) ∈ A.1 := Iff.rfl
theorem Sub.gc_map_comap_algEndo (f : M.algEndoSubalgebra) : GaloisConnection (Sub.sub_map_by_endomorphism (ι := ι) f) (Sub.sub_comap_by_endomorphism f) :=
  fun _ _ => Submodule.map_le_iff_le_comap
theorem Sub.sub_map_by_endomorphism_mul (f g : M.algEndoSubalgebra) (A : M.Sub ι) :
    A.sub_map_by_endomorphism (f * g) = (A.sub_map_by_endomorphism g).sub_map_by_endomorphism f :=
  Subtype.ext (Submodule.map_comp (LinearMap.compLeft g.1 ι) (LinearMap.compLeft f.1 ι) A.1)
theorem Sub.sub_map_by_endomorphism_one (A : M.Sub ι) : A.sub_map_by_endomorphism 1 = A :=
  Subtype.ext (Submodule.map_id A.1)
theorem Sub.sub_map_by_endomorphism_zero (A : M.Sub ι) : A.sub_map_by_endomorphism 0 = ⊥ :=
  Subtype.ext (Submodule.map_zero A.1)
theorem Sub.sub_map_by_endomorphism_add_le (f g : M.algEndoSubalgebra) (A : M.Sub ι) :
    A.sub_map_by_endomorphism (f + g) ≤ A.sub_map_by_endomorphism f ⊔ A.sub_map_by_endomorphism g := by
  rw [Sub.le_iff_forall_b_le, Sub.submodule_sup_carrier]
  rintro _ ⟨x, hx, rfl⟩
  exact Submodule.add_mem_sup (s := LinearMap.compLeft f.1 ι x) (t := LinearMap.compLeft g.1 ι x)
    ⟨x, hx, rfl⟩ ⟨x, hx, rfl⟩
private theorem matrix_mul_commutes_with_endomorphism (f : M.algEndoSubalgebra) (t : Matrix κ ι R) (x : ι → M.W) :
    multiplicative_action_instance M.W t (fun i => f.1 (x i)) = fun k => f.1 (multiplicative_action_instance M.W t x k) := by
  funext k
  simp only [mulVec_apply_x, map_sum, map_smul]
theorem Sub.sub_map_commutativity (f : M.algEndoSubalgebra) (t : Matrix κ ι R) (A : M.Sub ι) :
    (A.map t).sub_map_by_endomorphism f = (A.sub_map_by_endomorphism f).map t := by
  refine Subtype.ext ?_
  simp only [Sub.sub_map_by_endomorphism, Sub.map, ← Submodule.map_comp]
  exact congrArg (Submodule.map · A.1) (LinearMap.ext fun x => (matrix_mul_commutes_with_endomorphism f t x).symm)
theorem Sub.sub_pow_commutativity (f : M.algEndoSubalgebra) (U : M.Sub Unit) :
    (U.pow ι).sub_map_by_endomorphism f = (U.sub_map_by_endomorphism f).pow ι := by
  ext y
  simp only [Sub.mem_map_algEndo, Sub.mem_sub_pow]
  refine ⟨fun ⟨x, hx, h⟩ i => ⟨fun _ => x i, hx i, by subst h; rfl⟩, fun h => ?_⟩
  choose u hu e using h
  exact ⟨fun i => u i (), hu, funext fun i => congrFun (e i) ()⟩
def matrix_linear_map_algebraic_endomorphism_submodule (t : Matrix κ ι M.algEndoSubalgebra) : (ι → M.W) →ₗ[R] (κ → M.W) :=
  LinearMap.pi fun k => ∑ i, (t k i).1 ∘ₗ LinearMap.proj i
theorem matrix_endomorphism_apply (t : Matrix κ ι M.algEndoSubalgebra) (x : ι → M.W) (k : κ) :
    matrix_linear_map_algebraic_endomorphism_submodule t x k = ∑ i, (t k i).1 (x i) := by
  simp [matrix_linear_map_algebraic_endomorphism_submodule, LinearMap.sum_apply]
theorem matrix_graph_is_submodule (t : Matrix κ ι M.algEndoSubalgebra) :
    ∃ Γ ∈ M.D (ι ⊕ κ), ∀ x, x ∈ Γ ↔ (fun k => x (.inr k)) = matrix_linear_map_algebraic_endomorphism_submodule t fun i => x (.inl i) :=
  ⟨_, (submodule_constructions.sub_module_from_matrix_family fun k i => section_agrees_on_neighborhood (t k i)).2, fun x => by
    simp only [submodule_constructions.indexed_sub_iff_pointwise_sum fun k i => graph_satisfies_condition (t k i), funext_iff, matrix_endomorphism_apply]⟩
theorem matrix_map_preserves_submodule (t : Matrix κ ι M.algEndoSubalgebra) (A : M.Sub ι) : A.1.map (matrix_linear_map_algebraic_endomorphism_submodule t) ∈ M.D κ := by
  obtain ⟨Γ, hΓ, h⟩ := matrix_graph_is_submodule t
  exact submodule_constructions.left_factor_carrier_map (G := ⟨Γ, hΓ⟩) h A ▸ (submodule_constructions.left_factor_of_graph _ A).2
theorem matrix_comap_preserves_submodule (t : Matrix κ ι M.algEndoSubalgebra) (B : M.Sub κ) :
    B.1.comap (matrix_linear_map_algebraic_endomorphism_submodule t) ∈ M.D ι := by
  obtain ⟨Γ, hΓ, h⟩ := matrix_graph_is_submodule t
  exact submodule_constructions.right_factor_carrier_comap (G := ⟨Γ, hΓ⟩) h B ▸ (submodule_constructions.right_factor_of_graph _ B).2
def Sub.sub_map_matrix (t : Matrix κ ι M.algEndoSubalgebra) (A : M.Sub ι) : M.Sub κ :=
  ⟨A.1.map (matrix_linear_map_algebraic_endomorphism_submodule t), matrix_map_preserves_submodule t A⟩
def Sub.sub_comap_matrix (t : Matrix κ ι M.algEndoSubalgebra) (B : M.Sub κ) : M.Sub ι :=
  ⟨B.1.comap (matrix_linear_map_algebraic_endomorphism_submodule t), matrix_comap_preserves_submodule t B⟩
theorem compl_pair_gives_idempotent {A B : M.Sub Unit} (h : IsCompl A B) :
    ∃ e : M.algEndoSubalgebra, e * e = e ∧ Sub.sub_map_by_endomorphism e ⊤ = A ∧ Sub.sub_map_by_endomorphism (1 - e) ⊤ = B := by
  obtain ⟨Γ, e, hΓ, he⟩ := submodule_constructions.compl_unit_submodule_decomposition h
  have hA : ∀ w, (fun _ : Unit => e w) ∈ A.1 := fun w => ((he w _).1 rfl).1
  have adjoin_fixed_by_automorphism : ∀ a, (fun _ : Unit => a) ∈ A.1 → e a = a := fun a ha =>
    ((he a a).2 ⟨ha, by rw [sub_self]; exact B.1.zero_mem⟩).symm
  refine ⟨⟨e, is_algebraic_iff_exists.2 ⟨Γ, hΓ⟩⟩, Subtype.ext (LinearMap.ext fun w => adjoin_fixed_by_automorphism _ (hA w)), ?_, ?_⟩
  · ext x
    exact ⟨fun ⟨y, _, hy⟩ => hy ▸ hA (y ()), fun hx => ⟨x, by simp, funext fun i => adjoin_fixed_by_automorphism _ hx⟩⟩
  · ext x
    exact ⟨fun ⟨y, _, hy⟩ => hy ▸ ((he (y ()) _).1 rfl).2, fun hx => ⟨x, by simp, funext fun i =>
      sub_eq_self.2 ((he _ 0).2 ⟨A.1.zero_mem, by rw [sub_zero]; exact hx⟩).symm⟩⟩
private theorem idempotent_apply_apply {e : M.algEndoSubalgebra} (he : e * e = e) (w : M.W) : e.1 (e.1 w) = e.1 w :=
  LinearMap.congr_fun (congrArg Subtype.val he) w
private theorem mem_span_single_element_iff {g : M.algEndoSubalgebra} {w : M.W} :
    (fun _ : Unit => w) ∈ (Sub.sub_map_by_endomorphism g (⊤ : M.Sub Unit)).1 ↔ ∃ u, g.1 u = w :=
  ⟨fun ⟨x, _, hx⟩ => ⟨x (), congrFun hx ()⟩,
    fun ⟨u, hu⟩ => ⟨fun _ => u, by simp, funext fun _ => hu⟩⟩
theorem idempotent_unique_by_complement_pair {e e' : M.algEndoSubalgebra} (he : e * e = e) (coroot_commutes_with_other_e : e' * e' = e')
    (h₁ : Sub.sub_map_by_endomorphism e (⊤ : M.Sub Unit) = Sub.sub_map_by_endomorphism e' ⊤)
    (h₂ : Sub.sub_map_by_endomorphism (1 - e) (⊤ : M.Sub Unit) = Sub.sub_map_by_endomorphism (1 - e') ⊤) : e = e' := by
  have k : ∀ {g g' : M.algEndoSubalgebra}, g' * g' = g' → Sub.sub_map_by_endomorphism g (⊤ : M.Sub Unit) = Sub.sub_map_by_endomorphism g' ⊤ →
      g' * g = g := fun {g g'} hg' h => Subtype.ext <| LinearMap.ext fun w => by
    obtain ⟨u, hu⟩ := mem_span_single_element_iff.1 (h ▸ (mem_span_single_element_iff (g := g)).2 ⟨w, rfl⟩)
    show g'.1 (g.1 w) = g.1 w
    rw [← hu, idempotent_apply_apply hg']
  have h₃ := k (IsIdempotentElem.one_sub coroot_commutes_with_other_e) h₂
  simpa [mul_sub, sub_mul, k coroot_commutes_with_other_e h₁] using h₃.symm
theorem idempotent_decomposition_of_submodule {e : M.algEndoSubalgebra} (he : e * e = e) (S : M.Sub ι) :
    S.sub_map_by_endomorphism e ≤ S ↔ S = S ⊓ Sub.sub_map_by_endomorphism e ⊤ ⊔ S ⊓ Sub.sub_map_by_endomorphism (1 - e) ⊤ := by
  refine ⟨fun hS => ?_, fun hS => Sub.le_iff_forall_b_le.2 ?_⟩
  · refine le_antisymm (Sub.le_iff_forall_b_le.2 fun x hx => ?_) (sup_le inf_le_left inf_le_left)
    have hex : LinearMap.compLeft e.1 ι x ∈ S.1 := Sub.le_iff_forall_b_le.1 hS ⟨x, hx, rfl⟩
    rw [Sub.submodule_sup_carrier, show x = LinearMap.compLeft e.1 ι x + (x - LinearMap.compLeft e.1 ι x) by abel]
    exact Submodule.add_mem_sup ⟨hex, x, by simp, rfl⟩ ⟨S.1.sub_mem hx hex, x, by simp, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [hS, Sub.submodule_sup_carrier] at hx
    obtain ⟨_, ⟨haS, y, -, rfl⟩, _, ⟨-, z, -, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hx
    refine (congrArg (· ∈ S.1) (funext fun i => ?_ : _ = LinearMap.compLeft e.1 ι y)).mpr haS
    simp [idempotent_apply_apply he]
private theorem Sub.map_and_smul_inverse_relation (f : M.algEndoSubalgebraˣ) (A : M.Sub ι) :
    A.sub_map_by_endomorphism f.1 = A.sub_comap_by_endomorphism f⁻¹.1 := by
  refine le_antisymm ((Sub.gc_map_comap_algEndo _).le_iff_le.1 ?_) ?_
  · rw [← Sub.sub_map_by_endomorphism_mul, Units.inv_mul, Sub.sub_map_by_endomorphism_one]
  · have h := (Sub.gc_map_comap_algEndo f.1).monotone_l ((Sub.gc_map_comap_algEndo (f⁻¹).1).l_u_le A)
    rwa [← Sub.sub_map_by_endomorphism_mul, Units.mul_inv, Sub.sub_map_by_endomorphism_one] at h
theorem exists_hom_extending_unit_action (f : M.algEndoSubalgebraˣ) :
    ∃ φ : M.Hom M, ∀ ι [Fintype ι] A, φ.app ι A = A.sub_map_by_endomorphism f.1 :=
  ⟨{ app := fun ι _ =>
      { toFun := fun A => A.sub_map_by_endomorphism f.1
        map_sup' := fun A B => (Sub.gc_map_comap_algEndo f.1).l_sup
        map_inf' := fun A B => by simpa only [Sub.map_and_smul_inverse_relation] using (Sub.gc_map_comap_algEndo (f⁻¹).1).u_inf
        map_top' := by simpa only [Sub.map_and_smul_inverse_relation] using (Sub.gc_map_comap_algEndo (f⁻¹).1).u_top
        map_bot' := (Sub.gc_map_comap_algEndo f.1).l_bot }
     eval_map_commutes_group_action_estimates := fun t A => Sub.sub_map_commutativity f.1 t A
     reindex_t_app := fun t B => by
       show (B.preimage_2 t).sub_map_by_endomorphism f.1 = (B.sub_map_by_endomorphism f.1).preimage_2 t
       ext x
       simp only [Sub.map_and_smul_inverse_relation, Sub.mem_comap_algEndo, Sub.mem_preimage_iff_x, matrix_mul_commutes_with_endomorphism] },
    fun _ _ _ => rfl⟩
private theorem map_eq_linear_map_composition (f : M.algEndoSubalgebra) (A : M.Sub ι) :
    A.sub_map_by_endomorphism f = submodule_constructions.left_factor_of_graph (submodule_constructions.diagonal_sub_from_base ι (section_agrees_on_neighborhood f)) A :=
  Subtype.ext (submodule_constructions.left_factor_carrier_map (graph_satisfies_condition f).unit_sub_iff_linear_relation A).symm
private theorem eq_algebra_map_algebraic_endomorphism_submodule_3 (f : M.algEndoSubalgebra) (A : M.Sub ι) :
    A.sub_comap_by_endomorphism f = submodule_constructions.right_factor_of_graph (submodule_constructions.diagonal_sub_from_base ι (section_agrees_on_neighborhood f)) A :=
  Subtype.ext (submodule_constructions.right_factor_carrier_comap (graph_satisfies_condition f).unit_sub_iff_linear_relation A).symm
theorem Hom.hom_induced_algebra_map_on_center {N : matroid_structure_entropy_decomposition_determinant_4.{u} R} (φ : M.Hom N) : ∃ ψ : M.algEndoSubalgebra →ₐ[R] N.algEndoSubalgebra,
    (∀ f, φ.app _ (section_agrees_on_neighborhood f) = section_agrees_on_neighborhood (ψ f)) ∧
    (∀ f ι [Fintype ι] (A : M.Sub ι), φ.app ι (A.sub_map_by_endomorphism f) = (φ.app ι A).sub_map_by_endomorphism (ψ f)) ∧
    ∀ f ι [Fintype ι] (A : M.Sub ι), φ.app ι (A.sub_comap_by_endomorphism f) = (φ.app ι A).sub_comap_by_endomorphism (ψ f) := by
  have ex : ∀ f : M.algEndoSubalgebra, ∃ g : N.algEndoSubalgebra, submodule_constructions.graph_of_linear_map_submodule_constructions_3 (φ.app _ (section_agrees_on_neighborhood f)) g.1 :=
    fun f => let ⟨g, hg⟩ := (graph_satisfies_condition f).primrec_fst_of_tuple φ; ⟨⟨g, is_algebraic_iff_exists.2 ⟨_, hg⟩⟩, hg⟩
  choose ψ hψ using ex
  have key : ∀ f g {Γ}, submodule_constructions.graph_of_linear_map_submodule_constructions_3 Γ (f : M.algEndoSubalgebra).1 →
      submodule_constructions.graph_of_linear_map_submodule_constructions_3 (φ.app _ Γ) (g : N.algEndoSubalgebra).1 → ψ f = g := fun f g _ h hg =>
    Subtype.ext ((hψ f).graph_determines_linear_map ((graph_satisfies_condition f).two_mul_sub_cancel h ▸ hg))
  have hcomm : ∀ r, ψ (algebraMap R M.algEndoSubalgebra r) = algebraMap R N.algEndoSubalgebra r := fun r =>
    key _ _ (submodule_constructions.scalar_endomorphism_is_graph r)
      (submodule_constructions.scalar_submodule_map_commute φ r ▸ submodule_constructions.scalar_endomorphism_is_graph r)
  have hg : ∀ f, φ.app _ (section_agrees_on_neighborhood f) = section_agrees_on_neighborhood (ψ f) := fun f => (hψ f).two_mul_sub_cancel (graph_satisfies_condition (ψ f))
  refine ⟨{ toFun := ψ
            map_one' := by simpa using hcomm 1
            map_mul' f g := key _ _ ((graph_satisfies_condition f).mul (graph_satisfies_condition g))
              (submodule_constructions.graph_composite_map_commute φ _ _ ▸ (hψ f).mul (hψ g))
            map_zero' := by simpa using hcomm 0
            map_add' f g := key _ _ ((graph_satisfies_condition f).add (graph_satisfies_condition g))
              (submodule_constructions.graph_sum_map_commute φ _ _ ▸ (hψ f).add (hψ g))
            commutes' := hcomm }, hg, fun f ι _ A => ?_, fun f ι _ A => ?_⟩ <;>
  simp only [map_eq_linear_map_composition, eq_algebra_map_algebraic_endomorphism_submodule_3, submodule_constructions.left_factor_map_commute, submodule_constructions.hom_commutes_with_pair_sub,
    submodule_constructions.hom_commutes_with_unit_sub_map, hg] <;> rfl
end matroid_structure_entropy_decomposition_determinant_4

end entropy_decomposition_determinant
