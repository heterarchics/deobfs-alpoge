module

public import Proofs.submodule_lattice_ops

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.submodule_constructions
open matroid_structure_entropy_decomposition_determinant_2
universe u
variable {R : Type} [CommRing R] {M N : matroid_structure_entropy_decomposition_determinant_2.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def graph_of_linear_map_submodule_constructions_2 (Γ : M.Sub (Unit ⊕ Unit)) (f : M.W →ₗ[R] M.W) : Prop := ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f (x (.inl ()))

theorem graph_of_linear_map_submodule_constructions_2.graph_determines_submodule_submodule_constructions_2 {Γ Δ : M.Sub (Unit ⊕ Unit)} {f} (h : graph_of_linear_map_submodule_constructions_2 Γ f) (h' : graph_of_linear_map_submodule_constructions_2 Δ f) : Γ = Δ :=
  Sub.ext fun x => (h x).trans (h' x).symm

theorem graph_of_linear_map_submodule_constructions_2.graph_determines_map {Γ : M.Sub (Unit ⊕ Unit)} {f g} (h : graph_of_linear_map_submodule_constructions_2 Γ f) (h' : graph_of_linear_map_submodule_constructions_2 Γ g) : f = g :=
  LinearMap.ext fun w => (h' (Sum.elim (fun _ => w) fun _ => f w)).1 ((h _).2 rfl)

theorem graph_of_linear_map_submodule_constructions_2.total_sum_of_squares {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : graph_of_linear_map_submodule_constructions_2 Γ f) : Γ.map (if_then_pick R Sum.inl) = ⊤ :=
  top_unique fun y _ => Sub.sub_map_of_linearMap_mem.2 ⟨Sum.elim y fun _ => f (y ()), (h _).2 rfl, rfl⟩

theorem graph_of_linear_map_submodule_constructions_2.mk_val_x {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : graph_of_linear_map_submodule_constructions_2 Γ f) :
    Γ ⊓ Sub.reindex_T (if_then_pick R Sum.inl) ⊥ = ⊥ := bot_unique fun x hx => by
  have left : x (.inl ()) = 0 := congrFun (Sub.sub_comap_of_linearMap_mem.1 hx.2) ()
  have right : x (.inr ()) = 0 := by rw [(h x).1 hx.1, left, map_zero]
  funext k
  cases k
  exacts [left, right]

theorem graph_existence_from_projection {Γ : M.Sub (Unit ⊕ Unit)} (total : Γ.map (if_then_pick R Sum.inl) = ⊤)
    (single : Γ ⊓ Sub.reindex_T (if_then_pick R Sum.inl) ⊥ = ⊥) : ∃ f, graph_of_linear_map_submodule_constructions_2 Γ f := by
  let p : Γ.1 →ₗ[R] M.W := LinearMap.proj (Sum.inl ()) ∘ₗ Γ.1.subtype
  have inj : Function.Injective p := (injective_iff_map_eq_zero p).2 fun x hx =>
    Subtype.ext (single.le ⟨x.2, Sub.sub_comap_of_linearMap_mem.2 (funext fun _ => hx)⟩)
  have surj : Function.Surjective p := fun w => by
    have mem : (fun _ => w) ∈ (Γ.map (if_then_pick R Sum.inl)).1 := total.ge trivial
    obtain ⟨x, hx, e⟩ := Sub.sub_map_of_linearMap_mem.1 mem
    exact ⟨⟨x, hx⟩, congrFun e ()⟩
  let e := LinearEquiv.ofBijective p ⟨inj, surj⟩
  refine ⟨LinearMap.proj (Sum.inr ()) ∘ₗ Γ.1.subtype ∘ₗ e.symm.toLinearMap, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · exact congrArg (fun y : Γ.1 => y.1 (.inr ())) (e.symm_apply_apply ⟨x, hx⟩).symm
  · refine Set.mem_of_eq_of_mem (funext fun k => ?_) (e.symm (x (.inl ()))).2
    cases k
    exacts [(e.apply_symm_apply _).symm, hx]

theorem graph_of_linear_map_submodule_constructions_2.primrec_fst_of_tuple {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : graph_of_linear_map_submodule_constructions_2 Γ f) (φ : M.Hom N) : ∃ g, graph_of_linear_map_submodule_constructions_2 (φ.app _ Γ) g :=
  graph_existence_from_projection (by rw [← φ.graded_component_homomorphism_compat, h.total_sum_of_squares, φ.hom_map_top_hom_submodule_lattice_action_2])
    (by rw [← φ.hom_map_bot_hom_submodule_lattice_action_2, ← φ.reindex_t_app, ← φ.hom_map_inf_hom_submodule_lattice_action_2, h.mk_val_x, φ.hom_map_bot_hom_submodule_lattice_action_2])

def computable_pair_computable_function_closure_5_2 (Γ : M.Sub (Unit ⊕ Unit)) (a b : μ) : M.Sub μ := Γ.reindex_T (if_then_pick R (Sum.elim (fun _ => a) fun _ => b))

theorem graph_of_linear_map_submodule_constructions_2.twisted_graph_membership {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : graph_of_linear_map_submodule_constructions_2 Γ f) {a b : μ} {x} :
    x ∈ (computable_pair_computable_function_closure_5_2 Γ a b).1 ↔ x b = f (x a) := Sub.sub_comap_of_linearMap_mem.trans (h _)

theorem twisted_graph_commutes_with_hom (φ : M.Hom N) (Γ : M.Sub (Unit ⊕ Unit)) (a b : μ) :
    φ.app μ (computable_pair_computable_function_closure_5_2 Γ a b) = computable_pair_computable_function_closure_5_2 (φ.app _ Γ) a b := φ.reindex_t_app _ Γ

def eigenvalue_submodule (M : matroid_structure_entropy_decomposition_determinant_2.{u} R) (r : R) : M.Sub (Unit ⊕ Unit) :=
  Sub.reindex_T (if_then_pick R Sum.inr - r • if_then_pick R Sum.inl) (⊥ : M.Sub Unit)

theorem scalar_endomorphism_satisfies_relation (r : R) : graph_of_linear_map_submodule_constructions_2 (eigenvalue_submodule M r) (algebraMap R (Module.End R M.W) r) := fun x => by
  rw [eigenvalue_submodule, Sub.mem_sub_comap, matrix_toLin_sub_apply, matrix_toLin_smul_apply, reindex_map_apply_eq_comp, reindex_map_apply_eq_comp, Sub.sub_bot_coe, Submodule.mem_bot,
    sub_eq_zero]
  exact ⟨fun h => congrFun h (), fun h => funext fun _ => h⟩

theorem hom_preserves_submodule_constructions (φ : M.Hom N) (r : R) : φ.app _ (eigenvalue_submodule M r) = eigenvalue_submodule N r := by
  rw [eigenvalue_submodule, φ.reindex_t_app, φ.hom_map_bot_hom_submodule_lattice_action_2, eigenvalue_submodule]

def sub_mul_product (Γ Δ : M.Sub (Unit ⊕ Unit)) : M.Sub (Unit ⊕ Unit) :=
  (computable_pair_computable_function_closure_5_2 Δ (0 : Fin 3) 1 ⊓ computable_pair_computable_function_closure_5_2 Γ 1 2).map (if_then_pick R (Sum.elim (fun _ => 0) fun _ => 2))

theorem graph_of_linear_map_submodule_constructions_2.mul {Γ Δ : M.Sub (Unit ⊕ Unit)} {f g : Module.End R M.W} (hf : graph_of_linear_map_submodule_constructions_2 Γ f) (hg : graph_of_linear_map_submodule_constructions_2 Δ g) :
    graph_of_linear_map_submodule_constructions_2 (sub_mul_product Γ Δ) (f * g) := fun x => Sub.sub_map_of_linearMap_mem.trans <| by
  constructor
  · rintro ⟨y, ⟨h₁, h₂⟩, rfl⟩
    exact (hf.twisted_graph_membership.1 h₂).trans (congrArg f (hg.twisted_graph_membership.1 h₁))
  · intro hx
    refine ⟨![x (.inl ()), g (x (.inl ())), x (.inr ())], ⟨hg.twisted_graph_membership.2 rfl, hf.twisted_graph_membership.2 hx⟩, funext fun k => ?_⟩
    cases k <;> rfl

theorem hom_preserves_sub_mul_product (φ : M.Hom N) (Γ Δ : M.Sub (Unit ⊕ Unit)) :
    φ.app _ (sub_mul_product Γ Δ) = sub_mul_product (φ.app _ Γ) (φ.app _ Δ) := by
  rw [sub_mul_product, φ.graded_component_homomorphism_compat, φ.hom_map_inf_hom_submodule_lattice_action_2, twisted_graph_commutes_with_hom, twisted_graph_commutes_with_hom, sub_mul_product]

def sub_add_product (Γ Δ : M.Sub (Unit ⊕ Unit)) : M.Sub (Unit ⊕ Unit) :=
  (computable_pair_computable_function_closure_5_2 Γ (0 : Fin 3) 1 ⊓ computable_pair_computable_function_closure_5_2 Δ 0 2).map
    (Matrix.fromRows (if_then_pick R fun _ => 0) (if_then_pick R (fun _ => 1) + if_then_pick R fun _ => 2))

theorem graph_of_linear_map_submodule_constructions_2.add {Γ Δ : M.Sub (Unit ⊕ Unit)} {f g : Module.End R M.W} (hf : graph_of_linear_map_submodule_constructions_2 Γ f) (hg : graph_of_linear_map_submodule_constructions_2 Δ g) :
    graph_of_linear_map_submodule_constructions_2 (sub_add_product Γ Δ) (f + g) := fun x => Sub.mem_sub_map.trans <| by
  simp only [matrix_toLin_fromRows, mulVec_add_2, reindex_map_apply_eq_comp]
  constructor
  · rintro ⟨y, ⟨h₁, h₂⟩, rfl⟩
    exact congrArg₂ (· + ·) (hf.twisted_graph_membership.1 h₁) (hg.twisted_graph_membership.1 h₂)
  · intro hx
    refine ⟨![x (.inl ()), f (x (.inl ())), g (x (.inl ()))], ⟨hf.twisted_graph_membership.2 rfl, hg.twisted_graph_membership.2 rfl⟩,
      funext fun k => ?_⟩
    cases k
    exacts [rfl, hx.symm]

theorem hom_preserves_sub_add_product (φ : M.Hom N) (Γ Δ : M.Sub (Unit ⊕ Unit)) :
    φ.app _ (sub_add_product Γ Δ) = sub_add_product (φ.app _ Γ) (φ.app _ Δ) := by
  rw [sub_add_product, φ.graded_component_homomorphism_compat, φ.hom_map_inf_hom_submodule_lattice_action_2, twisted_graph_commutes_with_hom, twisted_graph_commutes_with_hom, sub_add_product]

def project_right_via_graph (G : M.Sub (ι ⊕ κ)) (A : M.Sub ι) : M.Sub κ := (G ⊓ A.reindex_T (if_then_pick R Sum.inl)).map (if_then_pick R Sum.inr)
def project_left_via_graph (G : M.Sub (ι ⊕ κ)) (B : M.Sub κ) : M.Sub ι := (G ⊓ B.reindex_T (if_then_pick R Sum.inr)).map (if_then_pick R Sum.inl)

section
variable {G : M.Sub (ι ⊕ κ)} {F : (ι → M.W) →ₗ[R] (κ → M.W)}
  (hG : ∀ x, x ∈ G.1 ↔ (fun k => x (.inr k)) = F fun i => x (.inl i))
include hG

theorem project_right_carrier_eq_map (A : M.Sub ι) : (project_right_via_graph G A).1 = A.1.map F := Submodule.ext fun y => Sub.sub_map_of_linearMap_mem.trans
  ⟨fun ⟨x, hx, e⟩ => ⟨_, Sub.sub_comap_of_linearMap_mem.1 hx.2, ((hG x).1 hx.1).symm.trans e⟩,
    fun ⟨x, hx, e⟩ => ⟨Sum.elim x y, ⟨(hG _).2 e.symm, Sub.sub_comap_of_linearMap_mem.2 hx⟩, rfl⟩⟩

theorem project_left_carrier_eq_comap (B : M.Sub κ) : (project_left_via_graph G B).1 = B.1.comap F :=
  Submodule.ext fun y => Sub.sub_map_of_linearMap_mem.trans
    ⟨by rintro ⟨x, hx, rfl⟩
        exact Submodule.mem_comap.2 (Set.mem_of_eq_of_mem ((hG x).1 hx.1).symm (Sub.sub_comap_of_linearMap_mem.1 hx.2)),
      fun hy => ⟨Sum.elim y (F y), ⟨(hG _).2 rfl, Sub.sub_comap_of_linearMap_mem.2 hy⟩, rfl⟩⟩
end

theorem hom_preserves_project_right (φ : M.Hom N) (G : M.Sub (ι ⊕ κ)) (A : M.Sub ι) :
    φ.app κ (project_right_via_graph G A) = project_right_via_graph (φ.app _ G) (φ.app ι A) := by
  rw [project_right_via_graph, φ.graded_component_homomorphism_compat, φ.hom_map_inf_hom_submodule_lattice_action_2, φ.reindex_t_app, project_right_via_graph]

theorem hom_preserves_project_left (φ : M.Hom N) (G : M.Sub (ι ⊕ κ)) (B : M.Sub κ) :
    φ.app ι (project_left_via_graph G B) = project_left_via_graph (φ.app _ G) (φ.app κ B) := by
  rw [project_left_via_graph, φ.graded_component_homomorphism_compat, φ.hom_map_inf_hom_submodule_lattice_action_2, φ.reindex_t_app, project_left_via_graph]

def diagonal_sub_from_base (ι : Type) [Fintype ι] (Γ : M.Sub (Unit ⊕ Unit)) : M.Sub (ι ⊕ ι) :=
  Finset.univ.inf fun i => computable_pair_computable_function_closure_5_2 Γ (.inl i) (.inr i)

theorem graph_of_linear_map_submodule_constructions_2.diagonal_membership_characterization {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : graph_of_linear_map_submodule_constructions_2 Γ f) (x) :
    x ∈ (diagonal_sub_from_base ι Γ).1 ↔ (fun i => x (.inr i)) = f.compLeft ι fun i => x (.inl i) := by
  simp only [diagonal_sub_from_base, Sub.finset_inf_sub_coe, Submodule.mem_finsetInf, Finset.mem_univ, forall_const, h.twisted_graph_membership]
  exact funext_iff.symm

theorem hom_commutes_with_sub_module_construction (φ : M.Hom N) (Γ : M.Sub (Unit ⊕ Unit)) : φ.app _ (diagonal_sub_from_base ι Γ) = diagonal_sub_from_base ι (φ.app _ Γ) := by
  simp only [diagonal_sub_from_base, φ.hom_map_finset_inf_hom_submodule_lattice_action_2, twisted_graph_commutes_with_hom]

def sub_module_from_matrix_family (Γ : κ → ι → M.Sub (Unit ⊕ Unit)) : M.Sub (ι ⊕ κ) :=
  (Finset.univ.inf fun p : κ × ι => computable_pair_computable_function_closure_5_2 (Γ p.1 p.2) (Sum.inl p.2 : ι ⊕ κ × ι) (.inr p)).map
    (Matrix.fromRows (if_then_pick R Sum.inl) (Matrix.fromCols 0 (if_then_pick R Prod.fst).transpose))

theorem mem_sub_module_from_matrix_family_iff {Γ : κ → ι → M.Sub (Unit ⊕ Unit)} {f : κ → ι → M.W →ₗ[R] M.W}
    (h : ∀ k i, graph_of_linear_map_submodule_constructions_2 (Γ k i) (f k i)) (x) :
    x ∈ (sub_module_from_matrix_family Γ).1 ↔ ∀ k, x (.inr k) = ∑ i, f k i (x (.inl i)) := by
  have fibre : ∀ (z : κ × ι → M.W) k, base_tag_true M.W (if_then_pick R Prod.fst).transpose z k = ∑ i, z (k, i) := fun z k => by
    classical
    simp [mulVec_apply_x, if_then_pick, Fintype.sum_prod_type_right]
  simp only [sub_module_from_matrix_family, Sub.mem_sub_map, Sub.finset_inf_sub_coe, Submodule.mem_finsetInf, Finset.mem_univ, forall_const,
    (h _ _).twisted_graph_membership, matrix_toLin_fromRows, matrix_toLin_fromCols, mulVec_zero_2, zero_add, reindex_map_apply_eq_comp]
  constructor
  · rintro ⟨y, hy, rfl⟩ k
    exact (fibre _ k).trans (Finset.sum_congr rfl fun i _ => hy (k, i))
  · intro hx
    refine ⟨Sum.elim (fun i => x (.inl i)) fun p => f p.1 p.2 (x (.inl p.2)), fun _ => rfl, funext fun k => ?_⟩
    cases k with
    | inl i => rfl
    | inr k => exact (fibre _ k).trans (hx k).symm

theorem compl_gives_graph_of_linear_map {A B : M.Sub Unit} (h : IsCompl A B) : ∃ (Γ : M.Sub (Unit ⊕ Unit)) (e : M.W →ₗ[R] M.W),
    graph_of_linear_map_submodule_constructions_2 Γ e ∧ ∀ w v, v = e w ↔ (fun _ => v) ∈ A.1 ∧ (fun _ => w - v) ∈ B.1 := by
  let Γ : M.Sub (Unit ⊕ Unit) := A.reindex_T (if_then_pick R Sum.inr) ⊓ B.reindex_T (if_then_pick R Sum.inl - if_then_pick R Sum.inr)
  have mem : ∀ x, x ∈ Γ.1 ↔ x ∘ Sum.inr ∈ A.1 ∧ x ∘ Sum.inl - x ∘ Sum.inr ∈ B.1 := fun x =>
    and_congr Sub.sub_comap_of_linearMap_mem (by rw [SetLike.mem_coe, Sub.mem_sub_comap, matrix_toLin_sub_apply, reindex_map_apply_eq_comp, reindex_map_apply_eq_comp])
  have total : Γ.map (if_then_pick R Sum.inl) = ⊤ := top_unique fun y hy => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (h.sup_eq_top.ge hy)
    exact Sub.sub_map_of_linearMap_mem.2 ⟨Sum.elim (a + b) a, (mem _).2 ⟨ha, by simpa using hb⟩, rfl⟩
  have single : Γ ⊓ Sub.reindex_T (if_then_pick R Sum.inl) ⊥ = ⊥ := bot_unique fun x hx => by
    have left : x ∘ Sum.inl = 0 := Sub.sub_comap_of_linearMap_mem.1 hx.2
    obtain ⟨ha, hb⟩ := (mem x).1 hx.1
    have right : x ∘ Sum.inr = 0 := h.inf_eq_bot.le ⟨ha, by simpa [left] using hb⟩
    funext k
    cases k
    exacts [congrFun left _, congrFun right _]
  obtain ⟨e, he⟩ := graph_existence_from_projection total single
  exact ⟨Γ, e, he, fun w v => (he (Sum.elim (fun _ => w) fun _ => v)).symm.trans (mem _)⟩

end entropy_decomposition_determinant.submodule_constructions
