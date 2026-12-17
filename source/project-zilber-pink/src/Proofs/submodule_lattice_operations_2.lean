module

public import Proofs.matroid_submodule_lattice

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace matroid_structure_entropy_decomposition_determinant_4
variable {R : Type} [CommRing R] {M N P : matroid_structure_entropy_decomposition_determinant_4.{u} R} {ι κ μ J : Type} [Fintype ι] [Fintype κ]
  [Fintype μ] [Fintype J]

namespace Sub
omit [Fintype ι] in
@[ext] theorem ext {A B : M.Sub ι} (h : ∀ x, x ∈ A.1 ↔ x ∈ B.1) : A = B :=
  Subtype.ext (Submodule.ext h)
theorem le_iff_forall_b_le {A B : M.Sub ι} : A ≤ B ↔ A.1 ≤ B.1 := Iff.rfl
@[simp] theorem submodule_inf_carrier (A B : M.Sub ι) : (A ⊓ B).1 = A.1 ⊓ B.1 := rfl
@[simp] theorem submodule_sup_carrier (A B : M.Sub ι) : (A ⊔ B).1 = A.1 ⊔ B.1 := rfl
@[simp] theorem submodule_top_carrier : (⊤ : M.Sub ι).1 = ⊤ := rfl
@[simp] theorem sub_bot_coe : (⊥ : M.Sub ι).1 = ⊥ := rfl
@[simp] theorem sub_map_coe (t : Matrix κ ι R) (A : M.Sub ι) : (A.map t).1 = A.1.map (multiplicative_action_instance M.W t) := rfl
@[simp] theorem comap_of_matrix_submodule (t : Matrix κ ι R) (B : M.Sub κ) :
    (B.preimage_2 t).1 = B.1.comap (multiplicative_action_instance M.W t) := rfl
theorem mem_map_iff_exists {t : Matrix κ ι R} {A : M.Sub ι} {y} :
    y ∈ (A.map t).1 ↔ ∃ x ∈ A.1, multiplicative_action_instance M.W t x = y := Iff.rfl
theorem mem_preimage_iff_x {t : Matrix κ ι R} {B : M.Sub κ} {x} : x ∈ (B.preimage_2 t).1 ↔ multiplicative_action_instance M.W t x ∈ B.1 :=
  Iff.rfl
theorem mem_sub_sup {A : M.Sub ι} {B : M.Sub κ} {x} :
    x ∈ (A.sum_submodule B).1 ↔ (fun i => x (.inl i)) ∈ A.1 ∧ (fun k => x (.inr k)) ∈ B.1 := Iff.rfl
theorem mem_sub_iSup {A : J → M.Sub ι} {x} : x ∈ (Sub.iInf_mem_x A).1 ↔ ∀ j, (fun i => x (i, j)) ∈ (A j).1 :=
  Submodule.mem_iInf _
theorem mem_sub_pow {U : M.Sub Unit} {x} : x ∈ (U.pow ι).1 ↔ ∀ i, (fun _ : Unit => x i) ∈ U.1 :=
  Submodule.mem_iInf _
theorem mem_smul_map_unit {v : ι → R} {U : M.Sub Unit} {x} :
    x ∈ (U.vec_single_of_vanishing v).1 ↔ ∃ w : M.W, (fun _ : Unit => w) ∈ U.1 ∧ x = fun i => v i • w := by
  refine ⟨fun ⟨y, hy, hx⟩ => ⟨y (), hy, ?_⟩, fun ⟨w, hw, hx⟩ => ⟨_, hw, ?_⟩⟩ <;>
    · subst hx; funext i; simp [mulVec_apply_x]
instance : IsModularLattice (M.Sub ι) :=
  ⟨fun {_ y _} h => sup_inf_le_assoc_of_le (α := Submodule R (ι → M.W)) y.1 h⟩
theorem finset_sup_carrier (s : Finset J) (A : J → M.Sub ι) : (s.sup A).1 = s.sup fun j => (A j).1 := by
  induction s using Finset.cons_induction <;> simp [*]
theorem finset_inf_carrier (s : Finset J) (A : J → M.Sub ι) : (s.inf A).1 = s.inf fun j => (A j).1 := by
  induction s using Finset.cons_induction <;> simp [*]

theorem map_comap_galois_connection (t : Matrix κ ι R) : GaloisConnection (Sub.map (M := M) t) (Sub.preimage_2 t) :=
  fun _ _ => Submodule.map_le_iff_le_comap
theorem map_le_iff_le_comap_2 {t : Matrix κ ι R} {A : M.Sub ι} {B : M.Sub κ} : A.map t ≤ B ↔ A ≤ B.preimage_2 t :=
  map_comap_galois_connection t _ _
theorem sub_map_mono (t : Matrix κ ι R) {A B : M.Sub ι} (h : A ≤ B) : A.map t ≤ B.map t :=
  (map_comap_galois_connection t).monotone_l h
theorem sub_comap_mono (t : Matrix κ ι R) {A B : M.Sub κ} (h : A ≤ B) : A.preimage_2 t ≤ B.preimage_2 t :=
  (map_comap_galois_connection t).monotone_u h
theorem l_modular_identity (t : Matrix κ ι R) (A B : M.Sub ι) : (A ⊔ B).map t = A.map t ⊔ B.map t :=
  (map_comap_galois_connection t).l_sup
theorem sub_comap_inf (t : Matrix κ ι R) (A B : M.Sub κ) : (A ⊓ B).preimage_2 t = A.preimage_2 t ⊓ B.preimage_2 t :=
  (map_comap_galois_connection t).u_inf
@[simp] theorem sub_map_bot_submodule_lattice_operations_3 (t : Matrix κ ι R) : (⊥ : M.Sub ι).map t = ⊥ := (map_comap_galois_connection t).l_bot
@[simp] theorem sub_comap_top (t : Matrix κ ι R) : (⊤ : M.Sub κ).preimage_2 t = ⊤ := (map_comap_galois_connection t).u_top
theorem sub_map_map_comp (s : Matrix μ κ R) (t : Matrix κ ι R) (A : M.Sub ι) :
    (A.map t).map s = A.map (s * t) :=
  Subtype.ext (by simp [group_action_mul_compat_group_action_lie_algebra, Submodule.map_comp])
theorem sub_comap_compose (s : Matrix μ κ R) (t : Matrix κ ι R) (C : M.Sub μ) :
    (C.preimage_2 s).preimage_2 t = C.preimage_2 (s * t) :=
  Subtype.ext (by simp [group_action_mul_compat_group_action_lie_algebra, Submodule.comap_comp])
@[simp] theorem map_one_eq_self [DecidableEq ι] (A : M.Sub ι) : A.map (1 : Matrix ι ι R) = A :=
  Subtype.ext (by simp)
@[simp] theorem sub_comap_one_eq_self_matrix_split_and_selection [DecidableEq ι] (A : M.Sub ι) : A.preimage_2 (1 : Matrix ι ι R) = A :=
  Subtype.ext (by simp)
@[simp] theorem sub_map_zero_eq_bot (A : M.Sub ι) : A.map (0 : Matrix κ ι R) = ⊥ :=
  Subtype.ext (by simp)
@[simp] theorem sub_comap_zero_eq_top (B : M.Sub κ) : B.preimage_2 (0 : Matrix κ ι R) = ⊤ :=
  Subtype.ext (by simp)
theorem sub_map_inf_comap_eq (t : Matrix κ ι R) (A : M.Sub ι) (B : M.Sub κ) :
    (A ⊓ B.preimage_2 t).map t = A.map t ⊓ B := by
  ext y
  aesop
theorem comap_map_of_le_pow (t : Matrix κ ι R) (B : M.Sub κ) :
    (B.preimage_2 t).map t = (⊤ : M.Sub ι).map t ⊓ B := by
  rw [← sub_map_inf_comap_eq, top_inf_eq]
theorem sub_comap_map_eq (t : Matrix κ ι R) (A : M.Sub ι) :
    (A.map t).preimage_2 t = A ⊔ (⊥ : M.Sub κ).preimage_2 t :=
  Subtype.ext (Submodule.comap_map_eq _ _)
theorem sub_map_eq_comap_of_inverse_submodule_lattice_operations_3 [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R}
    (h : t * s = 1) (h' : s * t = 1) (A : M.Sub ι) : A.map t = A.preimage_2 s := by
  ext y
  rw [mem_map_iff_exists, mem_preimage_iff_x]
  exact ⟨fun ⟨x, hx, e⟩ => by rwa [← e, witt_matrix_action_mul, h', gl_rep_one],
    fun hy => ⟨_, hy, by rw [witt_matrix_action_mul, h, gl_rep_one]⟩⟩
theorem sub_comap_of_linearMap_mem {f : κ → ι} {B : M.Sub κ} {x} : x ∈ (B.preimage_2 (ite_choice R f)).1 ↔ x ∘ f ∈ B.1 := by
  rw [mem_preimage_iff_x, reindex_map_apply_eq_comp]
theorem sub_map_pi_index_mem_iff {f : κ → ι} {A : M.Sub ι} {y} :
    y ∈ (A.map (ite_choice R f)).1 ↔ ∃ x ∈ A.1, x ∘ f = y := by
  simp only [mem_map_iff_exists, reindex_map_apply_eq_comp]
theorem sub_sup_eq_inf_comap_inl_inr (A : M.Sub ι) (B : M.Sub κ) :
    A.sum_submodule B = A.preimage_2 (ite_choice R Sum.inl) ⊓ B.preimage_2 (ite_choice R Sum.inr) :=
  Subtype.ext (by simp only [submodule_inf_carrier, comap_of_matrix_submodule, diagonal_matrix_eq_funLeft]; rfl)
theorem of_special_T (A : J → M.Sub ι) :
    Sub.iInf_mem_x A = Finset.univ.inf fun j => (A j).preimage_2 (ite_choice R fun i => (i, j)) := by
  ext x
  simp [mem_sub_iSup, finset_inf_carrier]
  rfl
theorem sub_unit_pow_eq_inf_comap (U : M.Sub Unit) :
    U.pow ι = Finset.univ.inf fun i => U.preimage_2 (ite_choice R fun _ : Unit => i) := by
  ext x
  simp [mem_sub_pow, finset_inf_carrier]
  rfl
theorem sub_sup_monotone {A A' : M.Sub ι} {B B' : M.Sub κ} (h : A ≤ A') (h' : B ≤ B') :
    A.sum_submodule B ≤ A'.sum_submodule B' := by
  simpa only [sub_sup_eq_inf_comap_inl_inr] using inf_le_inf (sub_comap_mono _ h) (sub_comap_mono _ h')
theorem sub_supr_monotone {A B : J → M.Sub ι} (h : ∀ j, A j ≤ B j) : Sub.iInf_mem_x A ≤ Sub.iInf_mem_x B :=
  le_iff_forall_b_le.2 fun _ hx => mem_sub_iSup.2 fun j => le_iff_forall_b_le.1 (h j) (mem_sub_iSup.1 hx j)
theorem sub_pow_mono {U V : M.Sub Unit} (h : U ≤ V) : U.pow ι ≤ V.pow ι :=
  le_iff_forall_b_le.2 fun _ hx => mem_sub_pow.2 fun i => le_iff_forall_b_le.1 h (mem_sub_pow.1 hx i)
theorem image_monotone_subset (v : ι → R) {U V : M.Sub Unit} (h : U ≤ V) : U.vec_single_of_vanishing v ≤ V.vec_single_of_vanishing v := sub_map_mono _ h
@[simp] theorem top_tensor_top_eq_top : (⊤ : M.Sub ι).sum_submodule (⊤ : M.Sub κ) = ⊤ := by ext x; simp [mem_sub_sup]
@[simp] theorem pi_top_eq_top : Sub.iInf_mem_x (fun _ : J => (⊤ : M.Sub ι)) = ⊤ := by ext x; simp [mem_sub_iSup]
@[simp] theorem pow_top_eq_top_submodule_rank_relation_3 : (⊤ : M.Sub Unit).pow ι = ⊤ := by ext x; simp [mem_sub_pow]
@[simp] theorem bot_tensor_bot_eq_bot : (⊥ : M.Sub ι).sum_submodule (⊥ : M.Sub κ) = ⊥ := by
  ext x; simp [mem_sub_sup, funext_iff, Sum.forall]
@[simp] theorem pi_bot_eq_bot : Sub.iInf_mem_x (fun _ : J => (⊥ : M.Sub ι)) = ⊥ := by
  ext x; simp [mem_sub_iSup, funext_iff, forall_comm (α := J)]
@[simp] theorem bot_pow_eq_bot : (⊥ : M.Sub Unit).pow ι = ⊥ := by ext x; simp [mem_sub_pow, funext_iff]
theorem tensor_inf_distrib (A A' : M.Sub ι) (B B' : M.Sub κ) :
    A.sum_submodule B ⊓ A'.sum_submodule B' = (A ⊓ A').sum_submodule (B ⊓ B') := by
  ext x; simp only [submodule_inf_carrier, Submodule.mem_inf, mem_sub_sup]; tauto
theorem pi_inf_distrib (A B : J → M.Sub ι) : (Sub.iInf_mem_x fun j => A j ⊓ B j) = Sub.iInf_mem_x A ⊓ Sub.iInf_mem_x B := by
  ext x; simp only [submodule_inf_carrier, Submodule.mem_inf, mem_sub_iSup, forall_and]
theorem pow_inf_distrib (U V : M.Sub Unit) : (U ⊓ V).pow ι = U.pow ι ⊓ V.pow ι := by
  ext x; simp only [submodule_inf_carrier, Submodule.mem_inf, mem_sub_pow, forall_and]
theorem pi_sup_distrib (A B : J → M.Sub ι) : (Sub.iInf_mem_x fun j => A j ⊔ B j) = Sub.iInf_mem_x A ⊔ Sub.iInf_mem_x B := by
  refine le_antisymm (le_iff_forall_b_le.2 fun x hx => ?_)
    (sup_le (sub_supr_monotone fun _ => le_sup_left) (sub_supr_monotone fun _ => le_sup_right))
  choose a ha b hb hab using fun j => Submodule.mem_sup.1 (mem_sub_iSup.1 hx j)
  refine Submodule.mem_sup.2 ⟨fun p => a p.2 p.1, mem_sub_iSup.2 ha, fun p => b p.2 p.1, mem_sub_iSup.2 hb, ?_⟩
  exact funext fun p => congrFun (hab p.2) p.1
theorem pow_sup_distrib_submodule_lattice_operations (U V : M.Sub Unit) : (U ⊔ V).pow ι = U.pow ι ⊔ V.pow ι := by
  refine le_antisymm (le_iff_forall_b_le.2 fun x hx => ?_)
    (sup_le (sub_pow_mono le_sup_left) (sub_pow_mono le_sup_right))
  choose a ha b hb hab using fun i => Submodule.mem_sup.1 (mem_sub_pow.1 hx i)
  refine Submodule.mem_sup.2 ⟨fun i => a i (), mem_sub_pow.2 ha, fun i => b i (), mem_sub_pow.2 hb, ?_⟩
  exact funext fun i => congrFun (hab i) ()
theorem tensor_sup_distrib (A A' : M.Sub ι) (B B' : M.Sub κ) :
    (A ⊔ A').sum_submodule (B ⊔ B') = A.sum_submodule B ⊔ A'.sum_submodule B' := by
  refine le_antisymm (le_iff_forall_b_le.2 fun x hx => ?_)
    (sup_le (sub_sup_monotone le_sup_left le_sup_left) (sub_sup_monotone le_sup_right le_sup_right))
  obtain ⟨a, ha, a', ha', e⟩ := Submodule.mem_sup.1 (mem_sub_sup.1 hx).1
  obtain ⟨b, hb, b', hb', e'⟩ := Submodule.mem_sup.1 (mem_sub_sup.1 hx).2
  refine Submodule.mem_sup.2
    ⟨Sum.elim a b, mem_sub_sup.2 ⟨ha, hb⟩, Sum.elim a' b', mem_sub_sup.2 ⟨ha', hb'⟩, ?_⟩
  exact funext (Sum.rec (congrFun e) (congrFun e'))
theorem map_pow_commute_mul_vec (t : Matrix κ ι R) (v : ι → R) (U : M.Sub Unit) :
    (U.vec_single_of_vanishing v).map t = U.vec_single_of_vanishing (t.mulVec v) := by
  simp only [Sub.vec_single_of_vanishing, sub_map_map_comp]
  rfl
end Sub

namespace Hom
@[ext] theorem ext {φ ψ : M.Hom N} (h : ∀ ι [Fintype ι] A, φ.app ι A = ψ.app ι A) : φ = ψ := by
  cases φ; cases ψ
  congr
  funext ι _
  exact DFunLike.ext _ _ (h ι)
protected def identity_is_polynomial_growth (M : matroid_structure_entropy_decomposition_determinant_4.{u} R) : M.Hom M :=
  ⟨fun _ _ => BoundedLatticeHom.id _, fun _ _ => rfl, fun _ _ => rfl⟩
def comp (ψ : N.Hom P) (φ : M.Hom N) : M.Hom P where
  app ι _ := (ψ.app ι).comp (φ.app ι)
  eval_map_commutes_group_action_estimates t A := by simp [φ.eval_map_commutes_group_action_estimates, ψ.eval_map_commutes_group_action_estimates]
  reindex_t_app t A := by simp [φ.reindex_t_app, ψ.reindex_t_app]
@[simp] theorem hom_id_app (A : M.Sub ι) : (Hom.identity_is_polynomial_growth M).app ι A = A := rfl
@[simp] theorem hom_comp_app_hom_submodule_lattice_action_3 (ψ : N.Hom P) (φ : M.Hom N) (A : M.Sub ι) :
    (ψ.comp φ).app ι A = ψ.app ι (φ.app ι A) := rfl
variable (φ : M.Hom N)
@[simp] theorem hom_map_inf_hom_submodule_lattice_action_3 (A B : M.Sub ι) : φ.app ι (A ⊓ B) = φ.app ι A ⊓ φ.app ι B := map_inf _ _ _
@[simp] theorem hom_map_sup_hom_submodule_lattice_action_3 (A B : M.Sub ι) : φ.app ι (A ⊔ B) = φ.app ι A ⊔ φ.app ι B := map_sup _ _ _
@[simp] theorem hom_map_top_hom_submodule_lattice_action_3 : φ.app ι ⊤ = ⊤ := map_top _
@[simp] theorem hom_map_bot_hom_submodule_lattice_action_3 : φ.app ι ⊥ = ⊥ := map_bot _
theorem hom_map_finset_sup_hom_submodule_lattice_action_3 (s : Finset J) (A : J → M.Sub ι) :
    φ.app ι (s.sup A) = s.sup fun j => φ.app ι (A j) := map_finset_sup _ _ _
theorem hom_map_finset_inf_hom_submodule_lattice_action_3 (s : Finset J) (A : J → M.Sub ι) :
    φ.app ι (s.inf A) = s.inf fun j => φ.app ι (A j) := map_finset_inf _ _ _
theorem mono {A B : M.Sub ι} (h : A ≤ B) : φ.app ι A ≤ φ.app ι B := OrderHomClass.mono _ h
theorem hom_map_quotient_map (A : M.Sub ι) (B : M.Sub κ) :
    φ.app _ (A.sum_submodule B) = (φ.app ι A).sum_submodule (φ.app κ B) := by
  simp only [Sub.sub_sup_eq_inf_comap_inl_inr, hom_map_inf_hom_submodule_lattice_action_3, φ.reindex_t_app]
theorem hom_map_sSup (A : J → M.Sub ι) : φ.app _ (Sub.iInf_mem_x A) = Sub.iInf_mem_x fun j => φ.app ι (A j) := by
  simp only [Sub.of_special_T, hom_map_finset_inf_hom_submodule_lattice_action_3, φ.reindex_t_app]
theorem hom_map_pow (U : M.Sub Unit) : φ.app ι (U.pow ι) = (φ.app Unit U).pow ι := by
  simp only [Sub.sub_unit_pow_eq_inf_comap, hom_map_finset_inf_hom_submodule_lattice_action_3, φ.reindex_t_app]
theorem hom_map_smul_family (v : ι → R) (U : M.Sub Unit) : φ.app ι (U.vec_single_of_vanishing v) = (φ.app Unit U).vec_single_of_vanishing v :=
  φ.eval_map_commutes_group_action_estimates _ _
theorem product_eval {𝒰 : Set (M.Sub Unit)} {𝒱 : Set (N.Sub Unit)}
    (h : ∀ U ∈ 𝒰, sub_module_closure_inductive 𝒱 Unit (φ.app Unit U))
    {A : M.Sub ι} (hA : sub_module_closure_inductive 𝒰 ι A) : sub_module_closure_inductive 𝒱 ι (φ.app ι A) := by
  induction hA with
  | gen hU => exact h _ hU
  | _ => simp only [hom_map_bot_hom_submodule_lattice_action_3, hom_map_inf_hom_submodule_lattice_action_3, hom_map_sup_hom_submodule_lattice_action_3, φ.eval_map_commutes_group_action_estimates, φ.reindex_t_app]; constructor <;> assumption
theorem hom_eq_of_agree_on_spanning_set {ψ : M.Hom N} {𝒰 : Set (M.Sub Unit)} (h : ∀ U ∈ 𝒰, φ.app Unit U = ψ.app Unit U)
    {A : M.Sub ι} (hA : sub_module_closure_inductive 𝒰 ι A) : φ.app ι A = ψ.app ι A := by
  induction hA with
  | gen hU => exact h _ hU
  | _ => simp [*, φ.eval_map_commutes_group_action_estimates, ψ.eval_map_commutes_group_action_estimates, φ.reindex_t_app, ψ.reindex_t_app]
end Hom

namespace sub_module_closure_inductive
variable {𝒰 : Set (M.Sub Unit)}
theorem top (ι : Type) [Fintype ι] : sub_module_closure_inductive 𝒰 ι ⊤ := by
  simpa using sub_module_closure_inductive.comap (𝒰 := 𝒰) (0 : Matrix ι ι R) (sub_module_closure_inductive.bot ι)
theorem spanned_finset_sup (s : Finset J) {A : J → M.Sub ι} (h : ∀ j ∈ s, sub_module_closure_inductive 𝒰 ι (A j)) :
    sub_module_closure_inductive 𝒰 ι (s.sup A) :=
  Finset.sup_induction (.bot ι) (fun _ a _ b => .sup a b) h
theorem finset_inf_mem (s : Finset J) {A : J → M.Sub ι} (h : ∀ j ∈ s, sub_module_closure_inductive 𝒰 ι (A j)) :
    sub_module_closure_inductive 𝒰 ι (s.inf A) :=
  Finset.inf_induction (top ι) (fun _ a _ b => .inf a b) h
theorem sum_submodule {A : M.Sub ι} {B : M.Sub κ} (a : sub_module_closure_inductive 𝒰 ι A) (b : sub_module_closure_inductive 𝒰 κ B) :
    sub_module_closure_inductive 𝒰 _ (A.sum_submodule B) := by
  rw [Sub.sub_sup_eq_inf_comap_inl_inr]
  exact .inf (.comap _ a) (.comap _ b)
theorem iInf_mem_x {A : J → M.Sub ι} (h : ∀ j, sub_module_closure_inductive 𝒰 ι (A j)) : sub_module_closure_inductive 𝒰 _ (Sub.iInf_mem_x A) := by
  rw [Sub.of_special_T]
  exact finset_inf_mem _ fun j _ => .comap _ (h j)
theorem mono {𝒱 : Set (M.Sub Unit)} (h : ∀ U ∈ 𝒰, sub_module_closure_inductive 𝒱 Unit U) {A : M.Sub ι}
    (hA : sub_module_closure_inductive 𝒰 ι A) : sub_module_closure_inductive 𝒱 ι A := by
  induction hA with
  | gen hU => exact h _ hU
  | _ => constructor <;> assumption
end sub_module_closure_inductive

namespace group_action_on_matroid
variable {G : Type} [Group G] (a : group_action_on_matroid G M)
@[simp] theorem inv_mul_cancel_action (g : G) (A : M.Sub ι) : (a.hom g⁻¹).app ι ((a.hom g).app ι A) = A := by
  rw [← a.mul, inv_mul_cancel, a.one]
@[simp] theorem group_action_right_inverse (g : G) (A : M.Sub ι) : (a.hom g).app ι ((a.hom g⁻¹).app ι A) = A := by
  rw [← a.mul, mul_inv_cancel, a.one]
def group_action_order_iso (g : G) (ι : Type) [Fintype ι] : M.Sub ι ≃o M.Sub ι where
  toFun := (a.hom g).app ι
  invFun := (a.hom g⁻¹).app ι
  left_inv := a.inv_mul_cancel_action g
  right_inv := a.group_action_right_inverse g
  map_rel_iff' := ⟨fun h => by simpa using (a.hom g⁻¹).mono h, (a.hom g).mono⟩
@[simp] theorem group_action_order_iso_apply (g : G) (A : M.Sub ι) : a.group_action_order_iso g ι A = (a.hom g).app ι A := rfl
def preimage_2 {H : Type} [Group H] (f : H →* G) : group_action_on_matroid H M where
  hom h := a.hom (f h)
  one ι _ A := by simp [a.one]
  mul g h ι _ A := by simp [a.mul]
end group_action_on_matroid
end matroid_structure_entropy_decomposition_determinant_4

end entropy_decomposition_determinant
