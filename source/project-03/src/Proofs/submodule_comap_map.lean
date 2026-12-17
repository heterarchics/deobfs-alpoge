module

public import Proofs.matrix_linear_map

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.submodule_constructions
universe u

section Over
variable {R X Y Q X' Y' Q' : Type*} [CommRing R] [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  [AddCommGroup Q] [Module R Q] [AddCommGroup X'] [Module R X'] [AddCommGroup Y'] [Module R Y']
  [AddCommGroup Q'] [Module R Q']

def gen_set_at_j (j : X →ₗ[R] Y) (q : X →ₗ[R] Q) (S : Submodule R Q) : Submodule R Y := (S.comap q).map j

variable {j : X →ₗ[R] Y} {q : X →ₗ[R] Q} {j' : X' →ₗ[R] Y'} {q' : X' →ₗ[R] Q'}

theorem lift_sub_le_iff (hj : Function.Injective j) (hq : Function.Surjective q) {S T : Submodule R Q} :
    gen_set_at_j j q S ≤ gen_set_at_j j q T ↔ S ≤ T := by
  rw [gen_set_at_j, gen_set_at_j, Submodule.map_le_map_iff_of_injective hj, Submodule.comap_le_comap_iff_of_surjective hq]

theorem lift_sub_inf (hj : Function.Injective j) (S T : Submodule R Q) :
    gen_set_at_j j q (S ⊓ T) = gen_set_at_j j q S ⊓ gen_set_at_j j q T := by
  rw [gen_set_at_j, Submodule.comap_inf, Submodule.map_inf _ hj, gen_set_at_j, gen_set_at_j]

theorem comap_map_decomposition (Z : Submodule R X) : gen_set_at_j j q (Z.map q) = Z.map j ⊔ gen_set_at_j j q ⊥ := by
  rw [gen_set_at_j, Submodule.comap_map_eq, Submodule.map_sup, gen_set_at_j, Submodule.comap_bot]

theorem lift_sub_sup (hq : Function.Surjective q) (S T : Submodule R Q) :
    gen_set_at_j j q (S ⊔ T) = gen_set_at_j j q S ⊔ gen_set_at_j j q T := by
  have image : S ⊔ T = (S.comap q ⊔ T.comap q).map q := by
    rw [Submodule.map_sup, Submodule.map_comap_eq_of_surjective hq, Submodule.map_comap_eq_of_surjective hq]
  rw [image, comap_map_decomposition, Submodule.map_sup]
  exact sup_eq_left.2 (le_sup_of_le_left (Submodule.map_mono (Submodule.comap_mono bot_le)))

theorem comap_map_comap_decomposition (Z : Submodule R Y) : gen_set_at_j j q ((Z.comap j).map q) = Z ⊓ gen_set_at_j j q ⊤ ⊔ gen_set_at_j j q ⊥ := by
  rw [comap_map_decomposition, Submodule.map_comap_eq, inf_comm, gen_set_at_j, gen_set_at_j, Submodule.comap_top, Submodule.map_top]

variable {a : Q →ₗ[R] Q'} {b : X →ₗ[R] X'} {c : Y →ₗ[R] Y'}

theorem closure_map_matrix (hq : Function.Surjective q) (hab : a ∘ₗ q = q' ∘ₗ b) (hcb : c ∘ₗ j = j' ∘ₗ b)
    (S : Submodule R Q) : gen_set_at_j j' q' (S.map a) = (gen_set_at_j j q S).map c ⊔ gen_set_at_j j' q' ⊥ := by
  have image : S.map a = ((S.comap q).map b).map q' := by
    rw [← Submodule.map_comp, ← hab, Submodule.map_comp, Submodule.map_comap_eq_of_surjective hq]
  rw [image, comap_map_decomposition, ← Submodule.map_comp, ← hcb, Submodule.map_comp, gen_set_at_j, gen_set_at_j]

theorem closure_comap_matrix (hj' : Function.Injective j') (hab : a ∘ₗ q = q' ∘ₗ b) (hcb : c ∘ₗ j = j' ∘ₗ b)
    (S : Submodule R Q') : gen_set_at_j j q (S.comap a) = (gen_set_at_j j' q' S).comap c ⊓ gen_set_at_j j q ⊤ := by
  have preimage : (S.comap a).comap q = ((gen_set_at_j j' q' S).comap c).comap j := by
    rw [← Submodule.comap_comp, hab, ← Submodule.comap_comp, hcb, Submodule.comap_comp, Submodule.comap_comp, gen_set_at_j,
      Submodule.comap_map_eq_of_injective hj']
  rw [gen_set_at_j, preimage, Submodule.map_comap_eq, inf_comm, gen_set_at_j, gen_set_at_j, Submodule.comap_top, Submodule.map_top]
end Over

section sigma_type_of_fin_pairs
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] {ι ι' κ : Type}

def curry_indexed (A : Submodule R (κ → W)) (ι : Type) : (ι → A) →ₗ[R] (ι × κ → W) where
  toFun y p := (y p.1).1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem curry_indexed_injective (A : Submodule R (κ → W)) : Function.Injective (curry_indexed A ι) :=
  fun _ _ e => funext fun i => Subtype.ext (funext fun k => congrFun e (i, k))

theorem comp_left_surjective {X Q : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Q] [Module R Q]
    {q : X →ₗ[R] Q} (hq : Function.Surjective q) : Function.Surjective (q.compLeft ι) :=
  hq.comp_left

theorem comp_left_matrix_commute [Fintype ι] {X Q : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Q] [Module R Q]
    (q : X →ₗ[R] Q) (t : Matrix ι' ι R) : base_tag_true Q t ∘ₗ q.compLeft ι = q.compLeft ι' ∘ₗ base_tag_true X t := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [mulVec_apply_x]

open Classical in
theorem curry_matrix_kronecker_commute [Fintype ι] [Fintype κ] (A : Submodule R (κ → W)) (t : Matrix ι' ι R) :
    base_tag_true W (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ∘ₗ curry_indexed A ι = curry_indexed A ι' ∘ₗ base_tag_true A t := by
  refine LinearMap.ext fun x => funext fun p => ?_
  simp [mulVec_apply_x, curry_indexed, Fintype.sum_prod_type, Matrix.one_apply]

theorem eval_index_apply [Fintype ι] {I : Type} {V : I → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    (t : Matrix ι' ι R) (x : ι → ∀ i, V i) (i : I) :
    (fun k => base_tag_true (∀ i, V i) t x k i) = base_tag_true (V i) t fun k => x k i := by
  funext k
  simp [mulVec_apply_x]
end sigma_type_of_fin_pairs

end entropy_decomposition_determinant.submodule_constructions
