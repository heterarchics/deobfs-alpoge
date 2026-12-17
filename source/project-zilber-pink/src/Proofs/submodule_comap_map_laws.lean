module

public import Proofs.matrix_linear_map_algebra

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.submodule_constructions
universe u

section Over
variable {R X Y Q X' Y' Q' : Type*} [CommRing R] [AddCommGroup X] [Module R X] [AddCommGroup Y]
  [Module R Y] [AddCommGroup Q] [Module R Q] [AddCommGroup X'] [Module R X'] [AddCommGroup Y']
  [Module R Y'] [AddCommGroup Q'] [Module R Q']

def gen_set_at_j (j : X →ₗ[R] Y) (q : X →ₗ[R] Q) (S : Submodule R Q) : Submodule R Y := (S.comap q).map j

variable {j : X →ₗ[R] Y} {q : X →ₗ[R] Q} {j' : X' →ₗ[R] Y'} {q' : X' →ₗ[R] Q'}

theorem lift_sub_le_iff (hj : Function.Injective j) (hq : Function.Surjective q) {S T : Submodule R Q} :
    gen_set_at_j j q S ≤ gen_set_at_j j q T ↔ S ≤ T :=
  (Submodule.map_le_map_iff_of_injective hj _ _).trans
    (Submodule.comap_le_comap_iff_of_surjective hq)

theorem lift_sub_inf (hj : Function.Injective j) (S T : Submodule R Q) :
    gen_set_at_j j q (S ⊓ T) = gen_set_at_j j q S ⊓ gen_set_at_j j q T := by
  simp only [gen_set_at_j, Submodule.comap_inf]
  exact Submodule.map_inf _ hj

theorem comap_map_of_submodule (Z : Submodule R X) : gen_set_at_j j q (Z.map q) = Z.map j ⊔ gen_set_at_j j q ⊥ := by
  simp only [gen_set_at_j, Submodule.comap_map_eq, Submodule.map_sup, Submodule.comap_bot]

theorem lift_sub_sup (hq : Function.Surjective q) (S T : Submodule R Q) :
    gen_set_at_j j q (S ⊔ T) = gen_set_at_j j q S ⊔ gen_set_at_j j q T := by
  rw [← Submodule.map_sup_comap_of_surjective hq S T, comap_map_of_submodule, Submodule.map_sup]
  exact sup_eq_left.2 (le_sup_of_le_left (Submodule.map_mono (Submodule.comap_mono bot_le)))

theorem comap_map_comap_identity (Z : Submodule R Y) :
    gen_set_at_j j q ((Z.comap j).map q) = Z ⊓ gen_set_at_j j q ⊤ ⊔ gen_set_at_j j q ⊥ := by
  rw [comap_map_of_submodule, Submodule.map_comap_eq, inf_comm]
  simp only [gen_set_at_j, Submodule.comap_top, Submodule.map_top]

variable {a : Q →ₗ[R] Q'} {b : X →ₗ[R] X'} {c : Y →ₗ[R] Y'}

theorem map_matrix_interval_module_maps (hq : Function.Surjective q) (hab : a ∘ₗ q = q' ∘ₗ b) (hcb : c ∘ₗ j = j' ∘ₗ b)
    (S : Submodule R Q) : gen_set_at_j j' q' (S.map a) = (gen_set_at_j j q S).map c ⊔ gen_set_at_j j' q' ⊥ := by
  have hS : S.map a = ((S.comap q).map b).map q' := by
    rw [← Submodule.map_comp, ← hab, Submodule.map_comp,
      Submodule.map_comap_eq_of_surjective hq]
  rw [hS, comap_map_of_submodule, ← Submodule.map_comp, ← hcb, Submodule.map_comp]
  rfl

theorem closure_comap_matrix_inf_upper_bound (hj' : Function.Injective j') (hab : a ∘ₗ q = q' ∘ₗ b)
    (hcb : c ∘ₗ j = j' ∘ₗ b) (S : Submodule R Q') :
    gen_set_at_j j q (S.comap a) = (gen_set_at_j j' q' S).comap c ⊓ gen_set_at_j j q ⊤ := by
  ext y
  simp only [gen_set_at_j, Submodule.mem_inf, Submodule.mem_comap, Submodule.mem_map, Submodule.mem_top,
    true_and]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h1 := LinearMap.congr_fun hab x
    have h2 := LinearMap.congr_fun hcb x
    simp only [LinearMap.comp_apply] at h1 h2
    exact ⟨⟨b x, by rw [← h1]; exact hx, h2.symm⟩, x, rfl⟩
  · rintro ⟨⟨z, hz, coeff_complex_height_bound⟩, x, rfl⟩
    have h1 := LinearMap.congr_fun hab x
    have h2 := LinearMap.congr_fun hcb x
    simp only [LinearMap.comp_apply] at h1 h2
    obtain rfl : z = b x := hj' (coeff_complex_height_bound.trans h2)
    exact ⟨x, by rw [h1]; exact hz, rfl⟩
end Over

section branch_cover_hypotheses_bundle
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] {ι ι' κ : Type}

def curry_indexed (A : Submodule R (κ → W)) (ι : Type) : (ι → A) →ₗ[R] (ι × κ → W) where
  toFun y p := (y p.1).1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem injective_of_comap_on_function_space (A : Submodule R (κ → W)) : Function.Injective (curry_indexed A ι) :=
  fun _ _ h => funext fun i => Subtype.ext (funext fun k => congrFun h (i, k))

theorem surjective_comp_left_of_surjective {X Q : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Q]
    [Module R Q] {q : X →ₗ[R] Q} (hq : Function.Surjective q) :
    Function.Surjective (q.compLeft ι) :=
  fun g => ⟨fun i => (hq (g i)).choose, funext fun i => (hq (g i)).choose_spec⟩

theorem comp_left_commutes_with_matrix_transform [Fintype ι] {X Q : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Q]
    [Module R Q] (q : X →ₗ[R] Q) (t : Matrix ι' ι R) :
    multiplicative_action_instance Q t ∘ₗ q.compLeft ι = q.compLeft ι' ∘ₗ multiplicative_action_instance X t := by
  refine LinearMap.ext fun x => funext fun k => ?_
  show ∑ i, t k i • q (x i) = q (∑ i, t k i • x i)
  simp [map_sum]

open Classical in
theorem kronecker_matrix_transform_commutes_with_submodule_map [Fintype ι] [Fintype κ] (A : Submodule R (κ → W)) (t : Matrix ι' ι R) :
    multiplicative_action_instance W (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ∘ₗ curry_indexed A ι =
      curry_indexed A ι' ∘ₗ multiplicative_action_instance A t := by
  refine LinearMap.ext fun y => funext fun p => ?_
  obtain ⟨i', k⟩ := p
  simp [mulVec_apply_x, curry_indexed, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Finset.sum_apply]

theorem matrix_transform_commutes_with_pointwise_evaluation [Fintype ι] {I : Type} {V : I → Type u} [∀ i, AddCommGroup (V i)]
    [∀ i, Module R (V i)] (t : Matrix ι' ι R) (x : ι → ∀ i, V i) (i : I) :
    (fun k => multiplicative_action_instance (∀ i, V i) t x k i) = multiplicative_action_instance (V i) t fun k => x k i := by
  funext k
  simp [mulVec_apply_x, Finset.sum_apply]
end branch_cover_hypotheses_bundle

end entropy_decomposition_determinant.submodule_constructions
