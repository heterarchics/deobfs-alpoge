module

public import Proofs.matroid_submodule_lattice

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u
set_option linter.unusedSectionVars false

namespace matroid_structure_entropy_decomposition_determinant_2
variable {R : Type} [CommRing R] {M N P : matroid_structure_entropy_decomposition_determinant_2.{u} R} {ι κ μ J : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype J]

namespace Sub
omit [Fintype ι] in
@[ext] theorem ext {A B : M.Sub ι} (h : ∀ x, x ∈ A.1 ↔ x ∈ B.1) : A = B := Subtype.ext (Submodule.ext h)
theorem le_iff_forall_b_le {A B : M.Sub ι} : A ≤ B ↔ A.1 ≤ B.1 := Iff.rfl
@[simp] theorem submodule_inf_carrier (A B : M.Sub ι) : (A ⊓ B).1 = A.1 ⊓ B.1 := rfl
@[simp] theorem submodule_sup_carrier (A B : M.Sub ι) : (A ⊔ B).1 = A.1 ⊔ B.1 := rfl
@[simp] theorem submodule_top_carrier : (⊤ : M.Sub ι).1 = ⊤ := rfl
@[simp] theorem sub_bot_coe : (⊥ : M.Sub ι).1 = ⊥ := rfl
@[simp] theorem sub_map_coe (t : Matrix κ ι R) (A : M.Sub ι) : (A.map t).1 = A.1.map (base_tag_true M.W t) := rfl
@[simp] theorem sub_comap_coe (t : Matrix κ ι R) (B : M.Sub κ) : (B.reindex_T t).1 = B.1.comap (base_tag_true M.W t) := rfl
theorem mem_sub_map {t : Matrix κ ι R} {A : M.Sub ι} {y} : y ∈ (A.map t).1 ↔ ∃ x ∈ A.1, base_tag_true M.W t x = y := Iff.rfl
theorem mem_sub_comap {t : Matrix κ ι R} {B : M.Sub κ} {x} : x ∈ (B.reindex_T t).1 ↔ base_tag_true M.W t x ∈ B.1 := Iff.rfl
theorem mem_sub_sup {A : M.Sub ι} {B : M.Sub κ} {x} :
    x ∈ (A.Sub_sum B).1 ↔ (fun i => x (.inl i)) ∈ A.1 ∧ (fun k => x (.inr k)) ∈ B.1 := Iff.rfl
theorem mem_sub_iSup {A : J → M.Sub ι} {x} : x ∈ (Sub.Sub_prod A).1 ↔ ∀ j, (fun i => x (i, j)) ∈ (A j).1 :=
  Submodule.mem_iInf _
theorem mem_sub_pow {U : M.Sub Unit} {x} : x ∈ (U.pow ι).1 ↔ ∀ i, (fun _ : Unit => x i) ∈ U.1 :=
  Submodule.mem_iInf _
theorem mem_vector_image_iff {v : ι → R} {U : M.Sub Unit} {x} :
    x ∈ (U.mod_index v).1 ↔ ∃ w : M.W, (fun _ : Unit => w) ∈ U.1 ∧ x = fun i => v i • w := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y (), hy, funext fun i => by simp [mulVec_apply_x]⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨_, hw, funext fun i => by simp [mulVec_apply_x]⟩
instance : IsModularLattice (M.Sub ι) := ⟨fun {x} y {z} h => sup_inf_le_assoc_of_le (x := x.1) y.1 (z := z.1) h⟩
theorem finset_sup_sub_coe (s : Finset J) (A : J → M.Sub ι) : (s.sup A).1 = s.sup fun j => (A j).1 :=
  Finset.apply_sup_eq_sup_comp (fun A : M.Sub ι => A.1) (fun _ _ => rfl) rfl
theorem finset_inf_sub_coe (s : Finset J) (A : J → M.Sub ι) : (s.inf A).1 = s.inf fun j => (A j).1 :=
  Finset.apply_inf_eq_inf_comp (fun A : M.Sub ι => A.1) (fun _ _ => rfl) rfl

theorem map_comap_galois_connection (t : Matrix κ ι R) : GaloisConnection (Sub.map (M := M) t) (Sub.reindex_T t) :=
  fun _ _ => Submodule.map_le_iff_le_comap
theorem sub_map_le_iff_le_comap {t : Matrix κ ι R} {A : M.Sub ι} {B : M.Sub κ} : A.map t ≤ B ↔ A ≤ B.reindex_T t :=
  map_comap_galois_connection t A B
theorem sub_map_mono (t : Matrix κ ι R) {A B : M.Sub ι} (h : A ≤ B) : A.map t ≤ B.map t :=
  (map_comap_galois_connection t).monotone_l h
theorem sub_comap_mono (t : Matrix κ ι R) {A B : M.Sub κ} (h : A ≤ B) : A.reindex_T t ≤ B.reindex_T t :=
  (map_comap_galois_connection t).monotone_u h
theorem map_sup_2 (t : Matrix κ ι R) (A B : M.Sub ι) : (A ⊔ B).map t = A.map t ⊔ B.map t := (map_comap_galois_connection t).l_sup
theorem sub_comap_inf (t : Matrix κ ι R) (A B : M.Sub κ) : (A ⊓ B).reindex_T t = A.reindex_T t ⊓ B.reindex_T t :=
  (map_comap_galois_connection t).u_inf
@[simp] theorem sub_map_bot_submodule_lattice_operations_3 (t : Matrix κ ι R) : (⊥ : M.Sub ι).map t = ⊥ := (map_comap_galois_connection t).l_bot
@[simp] theorem sub_comap_top (t : Matrix κ ι R) : (⊤ : M.Sub κ).reindex_T t = ⊤ := (map_comap_galois_connection t).u_top
theorem map_map_composition_hahn_series_coefficients_and_embeddings (s : Matrix μ κ R) (t : Matrix κ ι R) (A : M.Sub ι) : (A.map t).map s = A.map (s * t) :=
  Subtype.ext <| by simp [matrix_linear_map_comp, Submodule.map_comp]
theorem sub_comap_comap (s : Matrix μ κ R) (t : Matrix κ ι R) (C : M.Sub μ) : (C.reindex_T s).reindex_T t = C.reindex_T (s * t) :=
  Subtype.ext <| by simp [matrix_linear_map_comp, Submodule.comap_comp]
@[simp] theorem sub_map_one [DecidableEq ι] (A : M.Sub ι) : A.map (1 : Matrix ι ι R) = A := Subtype.ext <| by simp
@[simp] theorem sub_comap_one [DecidableEq ι] (A : M.Sub ι) : A.reindex_T (1 : Matrix ι ι R) = A := Subtype.ext <| by simp
@[simp] theorem sub_map_zero (A : M.Sub ι) : A.map (0 : Matrix κ ι R) = ⊥ := Subtype.ext <| by simp
@[simp] theorem sub_comap_zero (B : M.Sub κ) : B.reindex_T (0 : Matrix κ ι R) = ⊤ := Subtype.ext <| by simp
theorem sub_map_inf_comap (t : Matrix κ ι R) (A : M.Sub ι) (B : M.Sub κ) : (A ⊓ B.reindex_T t).map t = A.map t ⊓ B :=
  Subtype.ext Submodule.map_inf_eq_map_inf_comap.symm
theorem sub_map_comap (t : Matrix κ ι R) (B : M.Sub κ) : (B.reindex_T t).map t = (⊤ : M.Sub ι).map t ⊓ B := by
  rw [← sub_map_inf_comap, top_inf_eq]
theorem sub_comap_map (t : Matrix κ ι R) (A : M.Sub ι) : (A.map t).reindex_T t = A ⊔ (⊥ : M.Sub κ).reindex_T t :=
  Subtype.ext (Submodule.comap_map_eq _ _)
theorem sub_map_eq_comap_of_inverse_submodule_lattice_operations_2 [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : t * s = 1)
    (h' : s * t = 1) (A : M.Sub ι) : A.map t = A.reindex_T s := by
  refine le_antisymm (sub_map_le_iff_le_comap.2 ?_) ?_
  · rw [sub_comap_comap, h', sub_comap_one]
  · intro y hy
    exact ⟨_, hy, by rw [matrix_apply_mul, h, mulVec_one_x]⟩
theorem sub_comap_of_linearMap_mem {f : κ → ι} {B : M.Sub κ} {x} : x ∈ (B.reindex_T (if_then_pick R f)).1 ↔ x ∘ f ∈ B.1 := by
  rw [mem_sub_comap, reindex_map_apply_eq_comp]
theorem sub_map_of_linearMap_mem {f : κ → ι} {A : M.Sub ι} {y} : y ∈ (A.map (if_then_pick R f)).1 ↔ ∃ x ∈ A.1, x ∘ f = y := by
  simp only [mem_sub_map, reindex_map_apply_eq_comp]
theorem submodule_prod_eq_inf_map (A : M.Sub ι) (B : M.Sub κ) : A.Sub_sum B = A.reindex_T (if_then_pick R Sum.inl) ⊓ B.reindex_T (if_then_pick R Sum.inr) :=
  Sub.ext fun _ => mem_sub_sup.trans (and_congr sub_comap_of_linearMap_mem.symm sub_comap_of_linearMap_mem.symm)
theorem submodule_iinf_eq_inf_map (A : J → M.Sub ι) : Sub.Sub_prod A = Finset.univ.inf fun j => (A j).reindex_T (if_then_pick R fun i => (i, j)) :=
  Sub.ext fun x => by
    simp only [mem_sub_iSup, finset_inf_sub_coe, Submodule.mem_finsetInf, Finset.mem_univ, forall_const, sub_comap_of_linearMap_mem]
    rfl
theorem system_pow_as_aeval (U : M.Sub Unit) : U.pow ι = Finset.univ.inf fun i => U.reindex_T (if_then_pick R fun _ : Unit => i) :=
  Sub.ext fun x => by
    simp only [mem_sub_pow, finset_inf_sub_coe, Submodule.mem_finsetInf, Finset.mem_univ, forall_const, sub_comap_of_linearMap_mem]
    rfl
theorem submodule_prod_mono {A A' : M.Sub ι} {B B' : M.Sub κ} (h : A ≤ A') (h' : B ≤ B') : A.Sub_sum B ≤ A'.Sub_sum B' :=
  fun _ hx => ⟨h hx.1, h' hx.2⟩
theorem submodule_iinf_mono {A B : J → M.Sub ι} (h : ∀ j, A j ≤ B j) : Sub.Sub_prod A ≤ Sub.Sub_prod B :=
  fun _ hx => mem_sub_iSup.2 fun j => h j (mem_sub_iSup.1 hx j)
theorem submodule_unit_pow_mono {U V : M.Sub Unit} (h : U ≤ V) : U.pow ι ≤ V.pow ι :=
  fun _ hx => mem_sub_pow.2 fun j => h (mem_sub_pow.1 hx j)
theorem valuation_mono_sub (v : ι → R) {U V : M.Sub Unit} (h : U ≤ V) : U.mod_index v ≤ V.mod_index v := sub_map_mono _ h
@[simp] theorem submodule_prod_top : (⊤ : M.Sub ι).Sub_sum (⊤ : M.Sub κ) = ⊤ := by simp [submodule_prod_eq_inf_map]
@[simp] theorem submodule_iinf_top : Sub.Sub_prod (fun _ : J => (⊤ : M.Sub ι)) = ⊤ := top_unique fun _ _ => mem_sub_iSup.2 fun _ => trivial
@[simp] theorem submodule_unit_pow_top : (⊤ : M.Sub Unit).pow ι = ⊤ := top_unique fun _ _ => mem_sub_pow.2 fun _ => trivial
@[simp] theorem submodule_prod_bot : (⊥ : M.Sub ι).Sub_sum (⊥ : M.Sub κ) = ⊥ := bot_unique fun x hx => by
  funext k; cases k with
  | inl i => exact congrFun (show x ∘ Sum.inl = 0 from hx.1) i
  | inr i => exact congrFun (show x ∘ Sum.inr = 0 from hx.2) i
@[simp] theorem submodule_iinf_bot : Sub.Sub_prod (fun _ : J => (⊥ : M.Sub ι)) = ⊥ := bot_unique fun x hx => by
  funext p; exact congrFun (show (fun i => x (i, p.2)) = 0 from mem_sub_iSup.1 hx p.2) p.1
@[simp] theorem submodule_unit_pow_bot : (⊥ : M.Sub Unit).pow ι = ⊥ := bot_unique fun x hx => by
  funext i; exact congrFun (show (fun _ : Unit => x i) = 0 from mem_sub_pow.1 hx i) ()
theorem submodule_prod_inf_distrib (A A' : M.Sub ι) (B B' : M.Sub κ) : A.Sub_sum B ⊓ A'.Sub_sum B' = (A ⊓ A').Sub_sum (B ⊓ B') := by
  simp only [submodule_prod_eq_inf_map, sub_comap_inf]; ac_rfl
theorem submodule_iinf_inf_distrib (A B : J → M.Sub ι) : (Sub.Sub_prod fun j => A j ⊓ B j) = Sub.Sub_prod A ⊓ Sub.Sub_prod B :=
  Sub.ext fun x => by simp only [submodule_inf_carrier, Submodule.mem_inf, mem_sub_iSup, forall_and]
theorem submodule_unit_pow_inf_distrib (U V : M.Sub Unit) : (U ⊓ V).pow ι = U.pow ι ⊓ V.pow ι :=
  Sub.ext fun x => by simp only [submodule_inf_carrier, Submodule.mem_inf, mem_sub_pow, forall_and]
theorem sub_sup_sup_commute (A B : J → M.Sub ι) : (Sub.Sub_prod fun j => A j ⊔ B j) = Sub.Sub_prod A ⊔ Sub.Sub_prod B := by
  refine le_antisymm (fun x hx => ?_) (sup_le (submodule_iinf_mono fun _ => le_sup_left) (submodule_iinf_mono fun _ => le_sup_right))
  choose a ha b hb e using fun j => Submodule.mem_sup.1 (mem_sub_iSup.1 hx j)
  exact Submodule.mem_sup.2 ⟨fun p => a p.2 p.1, mem_sub_iSup.2 ha, fun p => b p.2 p.1, mem_sub_iSup.2 hb,
    funext fun p => congrFun (e p.2) p.1⟩
theorem pow_sup_eq (U V : M.Sub Unit) : (U ⊔ V).pow ι = U.pow ι ⊔ V.pow ι := by
  refine le_antisymm (fun x hx => ?_) (sup_le (submodule_unit_pow_mono le_sup_left) (submodule_unit_pow_mono le_sup_right))
  choose a ha b hb e using fun j => Submodule.mem_sup.1 (mem_sub_pow.1 hx j)
  exact Submodule.mem_sup.2 ⟨fun i => a i (), mem_sub_pow.2 ha, fun i => b i (), mem_sub_pow.2 hb,
    funext fun i => congrFun (e i) ()⟩
theorem residual_sup_sup (A A' : M.Sub ι) (B B' : M.Sub κ) : (A ⊔ A').Sub_sum (B ⊔ B') = A.Sub_sum B ⊔ A'.Sub_sum B' := by
  refine le_antisymm (fun x hx => ?_)
    (sup_le (submodule_prod_mono le_sup_left le_sup_left) (submodule_prod_mono le_sup_right le_sup_right))
  obtain ⟨a, ha, a', ha', e⟩ := Submodule.mem_sup.1 hx.1
  obtain ⟨b, hb, b', hb', e'⟩ := Submodule.mem_sup.1 hx.2
  refine Submodule.mem_sup.2 ⟨Sum.elim a b, ⟨ha, hb⟩, Sum.elim a' b', ⟨ha', hb'⟩, funext fun k => ?_⟩
  cases k with
  | inl i => exact congrFun e i
  | inr i => exact congrFun e' i
theorem sub_map_mul_vec (t : Matrix κ ι R) (v : ι → R) (U : M.Sub Unit) : (U.mod_index v).map t = U.mod_index (t.mulVec v) := by
  rw [mod_index, map_map_composition_hahn_series_coefficients_and_embeddings]; rfl
end Sub

namespace Hom
@[ext] theorem ext {φ ψ : M.Hom N} (h : ∀ ι [Fintype ι] A, φ.app ι A = ψ.app ι A) : φ = ψ := by
  cases φ; cases ψ
  congr
  funext ι _
  exact BoundedLatticeHom.ext (h ι)
protected def to_nnreal_instance (M : matroid_structure_entropy_decomposition_determinant_2.{u} R) : M.Hom M := ⟨fun _ _ => BoundedLatticeHom.id _, fun _ _ => rfl, fun _ _ => rfl⟩
def comp (ψ : N.Hom P) (φ : M.Hom N) : M.Hom P where
  app ι _ := (ψ.app ι).comp (φ.app ι)
  graded_component_homomorphism_compat t A := by simp only [BoundedLatticeHom.comp_apply, φ.graded_component_homomorphism_compat, ψ.graded_component_homomorphism_compat]
  reindex_t_app t A := by simp only [BoundedLatticeHom.comp_apply, φ.reindex_t_app, ψ.reindex_t_app]
@[simp] theorem hom_id_app (A : M.Sub ι) : (Hom.to_nnreal_instance M).app ι A = A := rfl
@[simp] theorem hom_comp_app_hom_submodule_lattice_action_2 (ψ : N.Hom P) (φ : M.Hom N) (A : M.Sub ι) : (ψ.comp φ).app ι A = ψ.app ι (φ.app ι A) := rfl
variable (φ : M.Hom N)
@[simp] theorem hom_map_inf_hom_submodule_lattice_action_2 (A B : M.Sub ι) : φ.app ι (A ⊓ B) = φ.app ι A ⊓ φ.app ι B := InfHomClass.map_inf _ A B
@[simp] theorem hom_map_sup_hom_submodule_lattice_action_2 (A B : M.Sub ι) : φ.app ι (A ⊔ B) = φ.app ι A ⊔ φ.app ι B := SupHomClass.map_sup _ A B
@[simp] theorem hom_map_top_hom_submodule_lattice_action_2 : φ.app ι ⊤ = ⊤ := (φ.app ι).map_top'
@[simp] theorem hom_map_bot_hom_submodule_lattice_action_2 : φ.app ι ⊥ = ⊥ := (φ.app ι).map_bot'
theorem hom_map_finset_sup_hom_submodule_lattice_action_2 (s : Finset J) (A : J → M.Sub ι) : φ.app ι (s.sup A) = s.sup fun j => φ.app ι (A j) :=
  map_finset_sup _ s A
theorem hom_map_finset_inf_hom_submodule_lattice_action_2 (s : Finset J) (A : J → M.Sub ι) : φ.app ι (s.inf A) = s.inf fun j => φ.app ι (A j) :=
  map_finset_inf _ s A
theorem mono {A B : M.Sub ι} (h : A ≤ B) : φ.app ι A ≤ φ.app ι B := OrderHomClass.mono _ h
theorem BaseChange_app (A : M.Sub ι) (B : M.Sub κ) : φ.app _ (A.Sub_sum B) = (φ.app ι A).Sub_sum (φ.app κ B) := by
  simp only [Sub.submodule_prod_eq_inf_map, hom_map_inf_hom_submodule_lattice_action_2, φ.reindex_t_app]
theorem hom_commutes_with_sInf (A : J → M.Sub ι) : φ.app _ (Sub.Sub_prod A) = Sub.Sub_prod fun j => φ.app ι (A j) := by
  simp only [Sub.submodule_iinf_eq_inf_map, map_finset_inf, Function.comp_def, φ.reindex_t_app]
theorem hom_commutes_with_pow (U : M.Sub Unit) : φ.app ι (U.pow ι) = (φ.app Unit U).pow ι := by
  simp only [Sub.system_pow_as_aeval, map_finset_inf, Function.comp_def, φ.reindex_t_app]
theorem hom_commutes_with_smul_span (v : ι → R) (U : M.Sub Unit) : φ.app ι (U.mod_index v) = (φ.app Unit U).mod_index v := φ.graded_component_homomorphism_compat _ U
theorem product_eval {𝒰 : Set (M.Sub Unit)} {𝒱 : Set (N.Sub Unit)} (h : ∀ U ∈ 𝒰, sub_module_closure_inductive 𝒱 Unit (φ.app Unit U))
    {A : M.Sub ι} (hA : sub_module_closure_inductive 𝒰 ι A) : sub_module_closure_inductive 𝒱 ι (φ.app ι A) := by
  induction hA with
  | gen hU => exact h _ hU
  | bot => rw [hom_map_bot_hom_submodule_lattice_action_2]; exact .bot _
  | inf _ _ a b => rw [hom_map_inf_hom_submodule_lattice_action_2]; exact a.inf b
  | sup _ _ a b => rw [hom_map_sup_hom_submodule_lattice_action_2]; exact a.sup b
  | map t _ a => rw [φ.graded_component_homomorphism_compat]; exact a.map t
  | comap t _ a => rw [φ.reindex_t_app]; exact a.comap t
theorem hom_agree_on_covered {ψ : M.Hom N} {𝒰 : Set (M.Sub Unit)} (h : ∀ U ∈ 𝒰, φ.app Unit U = ψ.app Unit U)
    {A : M.Sub ι} (hA : sub_module_closure_inductive 𝒰 ι A) : φ.app ι A = ψ.app ι A := by
  induction hA with
  | gen hU => exact h _ hU
  | bot => rw [hom_map_bot_hom_submodule_lattice_action_2, hom_map_bot_hom_submodule_lattice_action_2]
  | inf _ _ a b => rw [hom_map_inf_hom_submodule_lattice_action_2, hom_map_inf_hom_submodule_lattice_action_2, a, b]
  | sup _ _ a b => rw [hom_map_sup_hom_submodule_lattice_action_2, hom_map_sup_hom_submodule_lattice_action_2, a, b]
  | map t _ a => rw [φ.graded_component_homomorphism_compat, ψ.graded_component_homomorphism_compat, a]
  | comap t _ a => rw [φ.reindex_t_app, ψ.reindex_t_app, a]
end Hom

namespace sub_module_closure_inductive
variable {𝒰 : Set (M.Sub Unit)}
theorem top (ι : Type) [Fintype ι] : sub_module_closure_inductive 𝒰 ι ⊤ := by
  simpa using (sub_module_closure_inductive.bot (𝒰 := 𝒰) ι).comap (0 : Matrix ι ι R)
theorem covered_sup (s : Finset J) {A : J → M.Sub ι} (h : ∀ j ∈ s, sub_module_closure_inductive 𝒰 ι (A j)) : sub_module_closure_inductive 𝒰 ι (s.sup A) :=
  Finset.sup_induction (.bot ι) (fun _ a _ b => a.sup b) h
theorem covered_inf (s : Finset J) {A : J → M.Sub ι} (h : ∀ j ∈ s, sub_module_closure_inductive 𝒰 ι (A j)) : sub_module_closure_inductive 𝒰 ι (s.inf A) :=
  Finset.inf_induction (.top ι) (fun _ a _ b => a.inf b) h
theorem Sub_sum {A : M.Sub ι} {B : M.Sub κ} (a : sub_module_closure_inductive 𝒰 ι A) (b : sub_module_closure_inductive 𝒰 κ B) : sub_module_closure_inductive 𝒰 _ (A.Sub_sum B) := by
  rw [Sub.submodule_prod_eq_inf_map]; exact (a.comap _).inf (b.comap _)
theorem Sub_prod {A : J → M.Sub ι} (h : ∀ j, sub_module_closure_inductive 𝒰 ι (A j)) : sub_module_closure_inductive 𝒰 _ (Sub.Sub_prod A) := by
  rw [Sub.submodule_iinf_eq_inf_map]; exact covered_inf _ fun j _ => (h j).comap _
theorem mono {𝒱 : Set (M.Sub Unit)} (h : ∀ U ∈ 𝒰, sub_module_closure_inductive 𝒱 Unit U) {A : M.Sub ι} (hA : sub_module_closure_inductive 𝒰 ι A) : sub_module_closure_inductive 𝒱 ι A :=
  (Hom.to_nnreal_instance M).product_eval h hA
end sub_module_closure_inductive

namespace group_action_on_matroid
variable {G : Type} [Group G] (a : group_action_on_matroid G M)
@[simp] theorem app_inv_app_left (g : G) (A : M.Sub ι) : (a.hom g⁻¹).app ι ((a.hom g).app ι A) = A := by
  rw [← a.mul, inv_mul_cancel, a.one]
@[simp] theorem app_app_inv_right (g : G) (A : M.Sub ι) : (a.hom g).app ι ((a.hom g⁻¹).app ι A) = A := by
  rw [← a.mul, mul_inv_cancel, a.one]
def group_action_order_iso (g : G) (ι : Type) [Fintype ι] : M.Sub ι ≃o M.Sub ι where
  toFun := (a.hom g).app ι
  invFun := (a.hom g⁻¹).app ι
  left_inv := a.app_inv_app_left g
  right_inv := a.app_app_inv_right g
  map_rel_iff' := ⟨fun h => by simpa using (a.hom g⁻¹).mono h, (a.hom g).mono⟩
@[simp] theorem group_action_order_iso_apply (g : G) (A : M.Sub ι) : a.group_action_order_iso g ι A = (a.hom g).app ι A := rfl
def reindex_T {H : Type} [Group H] (f : H →* G) : group_action_on_matroid H M where
  hom h := a.hom (f h)
  one ι _ A := by rw [map_one, a.one]
  mul g h ι _ A := by rw [map_mul, a.mul]
end group_action_on_matroid
end matroid_structure_entropy_decomposition_determinant_2

end entropy_decomposition_determinant
