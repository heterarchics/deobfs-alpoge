module

public import Proofs.submodule_lattice_ops
import Proofs.graph_linear_map_submodule
import Proofs.submodule_comap_map

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace matroid_structure_entropy_decomposition_determinant_2
variable {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_2.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
def graph_of_linear_map_algebraic_endomorphism_submodule (M : matroid_structure_entropy_decomposition_determinant_2.{u} R) (f : M.W →ₗ[R] M.W) : Prop :=
  ∃ Γ ∈ M.D (Unit ⊕ Unit), ∀ x, x ∈ Γ ↔ x (.inr ()) = f (x (.inl ()))
private theorem is_algebraic_iff_exists {f : M.W →ₗ[R] M.W} : M.graph_of_linear_map_algebraic_endomorphism_submodule f ↔ ∃ Γ, submodule_constructions.graph_of_linear_map_submodule_constructions_2 Γ f :=
  ⟨fun ⟨Γ, hΓ, h⟩ => ⟨⟨Γ, hΓ⟩, h⟩, fun ⟨Γ, h⟩ => ⟨Γ.1, Γ.2, h⟩⟩
theorem graph_of_linear_map_algebraic_endomorphism_submodule.mul {f g : Module.End R M.W} (hf : M.graph_of_linear_map_algebraic_endomorphism_submodule f) (hg : M.graph_of_linear_map_algebraic_endomorphism_submodule g) : M.graph_of_linear_map_algebraic_endomorphism_submodule (f * g) := by
  obtain ⟨Γ, hΓ⟩ := is_algebraic_iff_exists.1 hf
  obtain ⟨Δ, hΔ⟩ := is_algebraic_iff_exists.1 hg
  exact is_algebraic_iff_exists.2 ⟨_, hΓ.mul hΔ⟩
theorem graph_of_linear_map_algebraic_endomorphism_submodule.add {f g : Module.End R M.W} (hf : M.graph_of_linear_map_algebraic_endomorphism_submodule f) (hg : M.graph_of_linear_map_algebraic_endomorphism_submodule g) : M.graph_of_linear_map_algebraic_endomorphism_submodule (f + g) := by
  obtain ⟨Γ, hΓ⟩ := is_algebraic_iff_exists.1 hf
  obtain ⟨Δ, hΔ⟩ := is_algebraic_iff_exists.1 hg
  exact is_algebraic_iff_exists.2 ⟨_, hΓ.add hΔ⟩
theorem is_algebraic_algebraMap (r : R) : M.graph_of_linear_map_algebraic_endomorphism_submodule (algebraMap R (Module.End R M.W) r) :=
  is_algebraic_iff_exists.2 ⟨_, submodule_constructions.scalar_endomorphism_satisfies_relation r⟩
def algEndoSubalgebra (M : matroid_structure_entropy_decomposition_determinant_2.{u} R) : Subalgebra R (Module.End R M.W) where
  carrier := {f | M.graph_of_linear_map_algebraic_endomorphism_submodule f}
  mul_mem' := graph_of_linear_map_algebraic_endomorphism_submodule.mul
  add_mem' := graph_of_linear_map_algebraic_endomorphism_submodule.add
  algebraMap_mem' := is_algebraic_algebraMap
theorem map_sub_mem_D (f : M.algEndoSubalgebra) (A : M.Sub ι) : A.1.map (LinearMap.compLeft f.1 ι) ∈ M.D ι := by
  obtain ⟨Γ, hΓ⟩ := is_algebraic_iff_exists.1 f.2
  exact submodule_constructions.project_right_carrier_eq_map hΓ.diagonal_membership_characterization A ▸ Subtype.prop _
def Sub.map_algEndo (f : M.algEndoSubalgebra) (A : M.Sub ι) : M.Sub ι := ⟨A.1.map (LinearMap.compLeft f.1 ι), map_sub_mem_D f A⟩
theorem comap_sub_mem_D (f : M.algEndoSubalgebra) (A : M.Sub ι) : A.1.comap (LinearMap.compLeft f.1 ι) ∈ M.D ι := by
  obtain ⟨Γ, hΓ⟩ := is_algebraic_iff_exists.1 f.2
  exact submodule_constructions.project_left_carrier_eq_comap hΓ.diagonal_membership_characterization A ▸ Subtype.prop _
def Sub.comap_algEndo (f : M.algEndoSubalgebra) (A : M.Sub ι) : M.Sub ι := ⟨A.1.comap (LinearMap.compLeft f.1 ι), comap_sub_mem_D f A⟩
theorem Sub.mem_map_algEndo {f : M.algEndoSubalgebra} {A : M.Sub ι} {y} :
    y ∈ (A.map_algEndo f).1 ↔ ∃ x ∈ A.1, (fun i => f.1 (x i)) = y := Iff.rfl
theorem Sub.mem_comap_algEndo {f : M.algEndoSubalgebra} {A : M.Sub ι} {x} :
    x ∈ (A.comap_algEndo f).1 ↔ (fun i => f.1 (x i)) ∈ A.1 := Iff.rfl
theorem Sub.gc_map_comap_algEndo (f : M.algEndoSubalgebra) : GaloisConnection (Sub.map_algEndo (ι := ι) f) (Sub.comap_algEndo f) :=
  fun _ _ => Submodule.map_le_iff_le_comap
theorem Sub.map_algEndo_mul (f g : M.algEndoSubalgebra) (A : M.Sub ι) : A.map_algEndo (f * g) = (A.map_algEndo g).map_algEndo f :=
  Sub.ext fun _ => ⟨fun ⟨x, hx, e⟩ => ⟨_, ⟨x, hx, rfl⟩, e⟩, fun ⟨_, ⟨x, hx, e'⟩, e⟩ => ⟨x, hx, by subst e' e; rfl⟩⟩
theorem Sub.map_algEndo_one (A : M.Sub ι) : A.map_algEndo 1 = A :=
  Sub.ext fun x => ⟨fun ⟨_, hy, e⟩ => e ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
theorem Sub.map_algEndo_zero (A : M.Sub ι) : A.map_algEndo 0 = ⊥ := bot_unique fun _ ⟨_, _, e⟩ => e.symm
theorem Sub.map_algEndo_add_le (f g : M.algEndoSubalgebra) (A : M.Sub ι) : A.map_algEndo (f + g) ≤ A.map_algEndo f ⊔ A.map_algEndo g := by
  rintro _ ⟨x, hx, rfl⟩
  exact Submodule.mem_sup.2 ⟨_, ⟨x, hx, rfl⟩, _, ⟨x, hx, rfl⟩, rfl⟩
theorem Sub.sub_map_commute_with_idempotent (f : M.algEndoSubalgebra) (t : Matrix κ ι R) (A : M.Sub ι) :
    (A.map t).map_algEndo f = (A.map_algEndo f).map t := Subtype.ext <| by
  change (A.1.map _).map _ = (A.1.map _).map _
  rw [← Submodule.map_comp, ← submodule_constructions.comp_left_matrix_commute, Submodule.map_comp]
theorem Sub.sub_pow_commute_with_idempotent (f : M.algEndoSubalgebra) (U : M.Sub Unit) : (U.pow ι).map_algEndo f = (U.map_algEndo f).pow ι := by
  refine Sub.ext fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact Sub.mem_sub_pow.2 fun i => ⟨_, Sub.mem_sub_pow.1 hx i, rfl⟩
  · choose x hx e using Sub.mem_sub_pow.1 hy
    exact ⟨fun i => x i (), Sub.mem_sub_pow.2 hx, funext fun i => congrFun (e i) ()⟩
def matrix_linear_map_algebraic_endomorphism_submodule (t : Matrix κ ι M.algEndoSubalgebra) : (ι → M.W) →ₗ[R] (κ → M.W) :=
  LinearMap.pi fun k => ∑ i, (t k i).1 ∘ₗ LinearMap.proj i
theorem matrix_linear_map_apply_algebraic_endomorphism_submodule (t : Matrix κ ι M.algEndoSubalgebra) (x : ι → M.W) (k : κ) : matrix_linear_map_algebraic_endomorphism_submodule t x k = ∑ i, (t k i).1 (x i) := by
  simp [matrix_linear_map_algebraic_endomorphism_submodule]
theorem graph_of_matrix_linear_map (t : Matrix κ ι M.algEndoSubalgebra) :
    ∃ Γ ∈ M.D (ι ⊕ κ), ∀ x, x ∈ Γ ↔ (fun k => x (.inr k)) = matrix_linear_map_algebraic_endomorphism_submodule t fun i => x (.inl i) := by
  choose Γ hΓ using fun k i => is_algebraic_iff_exists.1 (t k i).2
  refine ⟨_, (submodule_constructions.sub_module_from_matrix_family Γ).2, fun x => (submodule_constructions.mem_sub_module_from_matrix_family_iff hΓ x).trans ?_⟩
  simp only [funext_iff, matrix_linear_map_apply_algebraic_endomorphism_submodule]
theorem map_matrix_linear_map_is_submodule (t : Matrix κ ι M.algEndoSubalgebra) (A : M.Sub ι) : A.1.map (matrix_linear_map_algebraic_endomorphism_submodule t) ∈ M.D κ := by
  obtain ⟨Γ, hΓ, mem⟩ := graph_of_matrix_linear_map t
  exact submodule_constructions.project_right_carrier_eq_map (G := ⟨Γ, hΓ⟩) mem A ▸ Subtype.prop _
theorem comap_matrix_linear_map_is_submodule (t : Matrix κ ι M.algEndoSubalgebra) (B : M.Sub κ) : B.1.comap (matrix_linear_map_algebraic_endomorphism_submodule t) ∈ M.D ι := by
  obtain ⟨Γ, hΓ, mem⟩ := graph_of_matrix_linear_map t
  exact submodule_constructions.project_left_carrier_eq_comap (G := ⟨Γ, hΓ⟩) mem B ▸ Subtype.prop _
def Sub.sub_matrix_map (t : Matrix κ ι M.algEndoSubalgebra) (A : M.Sub ι) : M.Sub κ := ⟨A.1.map (matrix_linear_map_algebraic_endomorphism_submodule t), map_matrix_linear_map_is_submodule t A⟩
def Sub.sub_matrix_comap (t : Matrix κ ι M.algEndoSubalgebra) (B : M.Sub κ) : M.Sub ι := ⟨B.1.comap (matrix_linear_map_algebraic_endomorphism_submodule t), comap_matrix_linear_map_is_submodule t B⟩
def unit_graph_submodule (f : M.algEndoSubalgebra) : M.Sub (Unit ⊕ Unit) := ⟨f.2.choose, f.2.choose_spec.1⟩
theorem mem_graph_iff_cols_eq {f : M.algEndoSubalgebra} {x} : x ∈ (unit_graph_submodule f).1 ↔ x (.inr ()) = f.1 (x (.inl ())) := f.2.choose_spec.2 x
theorem compl_submodules_from_idempotent {A B : M.Sub Unit} (h : IsCompl A B) :
    ∃ e : M.algEndoSubalgebra, e * e = e ∧ Sub.map_algEndo e ⊤ = A ∧ Sub.map_algEndo (1 - e) ⊤ = B := by
  obtain ⟨Γ, e, hΓ, he⟩ := submodule_constructions.compl_gives_graph_of_linear_map h
  have fix : ∀ w, (fun _ => w) ∈ A.1 → w = e w := fun w hw => (he w w).2 ⟨hw, by rw [sub_self]; exact B.1.zero_mem⟩
  have kill : ∀ w, (fun _ => w) ∈ B.1 → 0 = e w := fun w hw => (he w 0).2 ⟨A.1.zero_mem, by rwa [sub_zero]⟩
  refine ⟨⟨e, is_algebraic_iff_exists.2 ⟨Γ, hΓ⟩⟩, Subtype.ext (LinearMap.ext fun w => (fix _ ((he w _).1 rfl).1).symm),
    Sub.ext fun y => ⟨?_, fun hy => ⟨y, trivial, funext fun _ => (fix _ hy).symm⟩⟩,
    Sub.ext fun y => ⟨?_, fun hy => ⟨y, trivial, funext fun _ => sub_eq_self.2 (kill _ hy).symm⟩⟩⟩
  · rintro ⟨x, -, rfl⟩
    exact ((he (x ()) _).1 rfl).1
  · rintro ⟨x, -, rfl⟩
    exact ((he (x ()) _).1 rfl).2
private theorem idempotent_apply_apply {e : M.algEndoSubalgebra} (he : e * e = e) (w : M.W) : e.1 (e.1 w) = e.1 w :=
  LinearMap.congr_fun (congrArg Subtype.val he) w
theorem idempotent_unique_by_ranges {e e' : M.algEndoSubalgebra} (he : e * e = e) (coroot_commutes_with_other_e : e' * e' = e')
    (h₁ : Sub.map_algEndo e (⊤ : M.Sub Unit) = Sub.map_algEndo e' ⊤)
    (h₂ : Sub.map_algEndo (1 - e) (⊤ : M.Sub Unit) = Sub.map_algEndo (1 - e') ⊤) : e = e' := by
  refine Subtype.ext (LinearMap.ext fun w => ?_)
  obtain ⟨a, -, ha⟩ := h₁.le (Sub.mem_map_algEndo.2 ⟨fun _ => w, trivial, rfl⟩)
  obtain ⟨b, -, hb⟩ := h₂.le (Sub.mem_map_algEndo.2 ⟨fun _ => w, trivial, rfl⟩)
  have ha : e'.1 (a ()) = e.1 w := congrFun ha ()
  have hb : b () - e'.1 (b ()) = w - e.1 w := congrFun hb ()
  have fix : e'.1 (e.1 w) = e.1 w := by rw [← ha, idempotent_apply_apply coroot_commutes_with_other_e]
  have kill : e'.1 (w - e.1 w) = 0 := by rw [← hb, map_sub, idempotent_apply_apply coroot_commutes_with_other_e, sub_self]
  rw [map_sub, fix, sub_eq_zero] at kill
  exact kill.symm
theorem submodule_decompose_by_idempotent {e : M.algEndoSubalgebra} (he : e * e = e) (S : M.Sub ι) :
    S.map_algEndo e ≤ S ↔ S = S ⊓ Sub.map_algEndo e ⊤ ⊔ S ⊓ Sub.map_algEndo (1 - e) ⊤ := by
  constructor
  · intro h
    refine le_antisymm (fun x hx => ?_) (sup_le inf_le_left inf_le_left)
    have hex : (fun i => e.1 (x i)) ∈ S.1 := h ⟨x, hx, rfl⟩
    exact Submodule.mem_sup.2 ⟨_, ⟨hex, x, trivial, rfl⟩, _, ⟨S.1.sub_mem hx hex, x, trivial, rfl⟩,
      add_sub_cancel _ x⟩
  · rintro h _ ⟨x, hx, rfl⟩
    obtain ⟨_, ⟨hy, y, -, rfl⟩, _, ⟨-, z, -, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (h.le hx)
    exact Set.mem_of_eq_of_mem (funext fun i => by simp [idempotent_apply_apply he]) hy
private theorem Sub.unit_sub_map_inverse (f : M.algEndoSubalgebraˣ) (A : M.Sub ι) : A.map_algEndo f.1 = A.comap_algEndo f⁻¹.1 := by
  refine le_antisymm ((Sub.gc_map_comap_algEndo _ _ _).1 ?_) fun x hx => ⟨_, hx, funext fun i => ?_⟩
  · rw [← Sub.map_algEndo_mul, Units.inv_mul, Sub.map_algEndo_one]
  · exact LinearMap.congr_fun (congrArg Subtype.val f.mul_inv) (x i)
private theorem Sub.sub_apply_commute (f : M.algEndoSubalgebra) (t : Matrix κ ι R) (B : M.Sub κ) :
    (B.reindex_T t).comap_algEndo f = (B.comap_algEndo f).reindex_T t := Subtype.ext <| by
  change (B.1.comap _).comap _ = (B.1.comap _).comap _
  rw [← Submodule.comap_comp, submodule_constructions.comp_left_matrix_commute, Submodule.comap_comp]
theorem exists_hom_from_unit (f : M.algEndoSubalgebraˣ) : ∃ φ : M.Hom M, ∀ ι [Fintype ι] A, φ.app ι A = A.map_algEndo f.1 := by
  refine ⟨⟨fun ι _ => ⟨⟨⟨Sub.map_algEndo f.1, fun _ _ => (Sub.gc_map_comap_algEndo _).l_sup⟩, fun A B => ?_⟩, ?_,
    (Sub.gc_map_comap_algEndo _).l_bot⟩, fun t A => Sub.sub_map_commute_with_idempotent _ t A, fun t B => ?_⟩, fun _ _ _ => rfl⟩
  · simp only [Sub.unit_sub_map_inverse]
    exact (Sub.gc_map_comap_algEndo _).u_inf
  · exact (Sub.unit_sub_map_inverse f ⊤).trans (Sub.gc_map_comap_algEndo _).u_top
  · change (B.reindex_T t).map_algEndo f.1 = (B.map_algEndo f.1).reindex_T t
    simp only [Sub.unit_sub_map_inverse, Sub.sub_apply_commute]
private theorem unit_element_satisfies_property (f : M.algEndoSubalgebra) : submodule_constructions.graph_of_linear_map_submodule_constructions_2 (unit_graph_submodule f) f.1 := fun _ => mem_graph_iff_cols_eq
private theorem eq_algebra_map_algebraic_endomorphism_submodule_2 (f : M.algEndoSubalgebra) (A : M.Sub ι) : A.map_algEndo f = submodule_constructions.project_right_via_graph (submodule_constructions.diagonal_sub_from_base ι (unit_graph_submodule f)) A :=
  Subtype.ext (submodule_constructions.project_right_carrier_eq_map (unit_element_satisfies_property f).diagonal_membership_characterization A).symm
private theorem eq_algebra_map_algebraic_endomorphism_submodule_3 (f : M.algEndoSubalgebra) (A : M.Sub ι) :
    A.comap_algEndo f = submodule_constructions.project_left_via_graph (submodule_constructions.diagonal_sub_from_base ι (unit_graph_submodule f)) A :=
  Subtype.ext (submodule_constructions.project_left_carrier_eq_comap (unit_element_satisfies_property f).diagonal_membership_characterization A).symm
theorem Hom.hom_induces_compatible_algebra_homomorphism {N : matroid_structure_entropy_decomposition_determinant_2.{u} R} (φ : M.Hom N) : ∃ ψ : M.algEndoSubalgebra →ₐ[R] N.algEndoSubalgebra,
    (∀ f, φ.app _ (unit_graph_submodule f) = unit_graph_submodule (ψ f)) ∧
    (∀ f ι [Fintype ι] (A : M.Sub ι), φ.app ι (A.map_algEndo f) = (φ.app ι A).map_algEndo (ψ f)) ∧
    ∀ f ι [Fintype ι] (A : M.Sub ι), φ.app ι (A.comap_algEndo f) = (φ.app ι A).comap_algEndo (ψ f) := by
  choose g hg using fun f : M.algEndoSubalgebra => (unit_element_satisfies_property f).primrec_fst_of_tuple φ
  let ψ : M.algEndoSubalgebra → N.algEndoSubalgebra := fun f => ⟨g f, is_algebraic_iff_exists.2 ⟨_, hg f⟩⟩
  have spec : ∀ {f : M.algEndoSubalgebra} {f' : N.algEndoSubalgebra} {Γ}, submodule_constructions.graph_of_linear_map_submodule_constructions_2 Γ f.1 → submodule_constructions.graph_of_linear_map_submodule_constructions_2 (φ.app _ Γ) f'.1 → ψ f = f' :=
    fun hΓ h => Subtype.ext ((hg _).graph_determines_map ((unit_element_satisfies_property _).graph_determines_submodule_submodule_constructions_2 hΓ ▸ h))
  have scalar : ∀ r, ψ (algebraMap R _ r) = algebraMap R _ r := fun r =>
    spec (submodule_constructions.scalar_endomorphism_satisfies_relation r) (submodule_constructions.hom_preserves_submodule_constructions φ r ▸ submodule_constructions.scalar_endomorphism_satisfies_relation r)
  have h_phi_preserves_submodule : ∀ f, φ.app _ (unit_graph_submodule f) = unit_graph_submodule (ψ f) := fun f => (hg f).graph_determines_submodule_submodule_constructions_2 (unit_element_satisfies_property (ψ f))
  refine ⟨{ toFun := ψ
            map_one' := by simpa using scalar 1
            map_zero' := by simpa using scalar 0
            map_mul' f f' := spec ((unit_element_satisfies_property f).mul (unit_element_satisfies_property f'))
              (submodule_constructions.hom_preserves_sub_mul_product φ _ _ ▸ (hg f).mul (hg f'))
            map_add' f f' := spec ((unit_element_satisfies_property f).add (unit_element_satisfies_property f'))
              (submodule_constructions.hom_preserves_sub_add_product φ _ _ ▸ (hg f).add (hg f'))
            commutes' := scalar }, h_phi_preserves_submodule, fun f ι _ A => ?_, fun f ι _ A => ?_⟩
  · rw [eq_algebra_map_algebraic_endomorphism_submodule_2, eq_algebra_map_algebraic_endomorphism_submodule_2, submodule_constructions.hom_preserves_project_right, submodule_constructions.hom_commutes_with_sub_module_construction, h_phi_preserves_submodule]
    rfl
  · rw [eq_algebra_map_algebraic_endomorphism_submodule_3, eq_algebra_map_algebraic_endomorphism_submodule_3, submodule_constructions.hom_preserves_project_left, submodule_constructions.hom_commutes_with_sub_module_construction, h_phi_preserves_submodule]
    rfl
end matroid_structure_entropy_decomposition_determinant_2

end entropy_decomposition_determinant
