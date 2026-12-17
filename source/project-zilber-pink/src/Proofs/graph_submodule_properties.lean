module

public import Proofs.submodule_lattice_operations_2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.submodule_constructions
open matroid_structure_entropy_decomposition_determinant_4
universe u
variable {R : Type} [CommRing R] {M N : matroid_structure_entropy_decomposition_determinant_4.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ]
  [Fintype μ]

def graph_of_linear_map_submodule_constructions_3 (Γ : M.Sub (Unit ⊕ Unit)) (f : M.W →ₗ[R] M.W) : Prop :=
  ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f (x (.inl ()))

theorem graph_of_linear_map_submodule_constructions_3.two_mul_sub_cancel {Γ Δ : M.Sub (Unit ⊕ Unit)} {f} (h : graph_of_linear_map_submodule_constructions_3 Γ f) (h' : graph_of_linear_map_submodule_constructions_3 Δ f) :
    Γ = Δ :=
  Sub.ext fun x => (h x).trans (h' x).symm

theorem graph_of_linear_map_submodule_constructions_3.graph_determines_linear_map {Γ : M.Sub (Unit ⊕ Unit)} {f g} (h : graph_of_linear_map_submodule_constructions_3 Γ f) (h' : graph_of_linear_map_submodule_constructions_3 Γ g) :
    f = g :=
  LinearMap.ext fun w => (h' (Sum.elim (fun _ => w) fun _ => f w)).1 ((h _).2 rfl)

theorem graph_of_linear_map_submodule_constructions_3.graph_inl_surjective {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : graph_of_linear_map_submodule_constructions_3 Γ f) :
    Γ.map (ite_choice R Sum.inl) = ⊤ :=
  Sub.ext fun x => iff_of_true
    (Sub.sub_map_pi_index_mem_iff.2 ⟨Sum.elim x fun _ => f (x ()), (h _).2 rfl, rfl⟩) (by simp)

theorem graph_of_linear_map_submodule_constructions_3.make_val_from_sign_int {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : graph_of_linear_map_submodule_constructions_3 Γ f) :
    Γ ⊓ Sub.preimage_2 (ite_choice R Sum.inl) ⊥ = ⊥ := by
  refine Sub.ext fun x => ?_
  simp only [Sub.submodule_inf_carrier, Submodule.mem_inf, Sub.sub_comap_of_linearMap_mem, Sub.sub_bot_coe, Submodule.mem_bot,
    h x]
  refine ⟨fun ⟨h1, h0⟩ => funext fun u => ?_, fun hx => by simp [hx]⟩
  have : x (.inl ()) = 0 := congrFun h0 ()
  rcases u with ⟨⟩ | ⟨⟩ <;> simp [h1, this]

theorem exists_graph_of_total_single {Γ : M.Sub (Unit ⊕ Unit)} (total : Γ.map (ite_choice R Sum.inl) = ⊤)
    (single : Γ ⊓ Sub.preimage_2 (ite_choice R Sum.inl) ⊥ = ⊥) : ∃ f, graph_of_linear_map_submodule_constructions_3 Γ f := by
  let π : Γ.1 →ₗ[R] M.W := (LinearMap.proj (.inl ())).comp Γ.1.subtype
  have inj : Function.Injective π := by
    refine (injective_iff_map_eq_zero π).2 fun x hx => Subtype.ext ?_
    have : (x : Unit ⊕ Unit → M.W) ∈ (Γ ⊓ Sub.preimage_2 (ite_choice R Sum.inl) ⊥).1 := by
      simp [funext_iff]
      exact fun _ => hx
    simpa [single] using this
  have surj : Function.Surjective π := fun w => by
    obtain ⟨x, hx, hxw⟩ :=
      Sub.sub_map_pi_index_mem_iff.1 (by simp [total] : (fun _ => w) ∈ (Γ.map (ite_choice R Sum.inl)).1)
    exact ⟨⟨x, hx⟩, congrFun hxw ()⟩
  let e := LinearEquiv.ofBijective π ⟨inj, surj⟩
  refine ⟨(LinearMap.proj (.inr ())).comp (Γ.1.subtype.comp e.symm.toLinearMap),
    fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · have he : e.symm (x (.inl ())) = ⟨x, hx⟩ := e.symm_apply_eq.2 rfl
    simp [he]
  · convert (e.symm (x (.inl ()))).2 using 1
    ext (⟨⟩ | ⟨⟩)
    exacts [(e.apply_symm_apply _).symm, hx]

theorem graph_of_linear_map_submodule_constructions_3.primrec_fst_of_tuple {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : graph_of_linear_map_submodule_constructions_3 Γ f) (φ : M.Hom N) :
    ∃ g, graph_of_linear_map_submodule_constructions_3 (φ.app _ Γ) g := by
  refine exists_graph_of_total_single ?_ ?_
  · rw [← φ.eval_map_commutes_group_action_estimates, h.graph_inl_surjective, Hom.hom_map_top_hom_submodule_lattice_action_3]
  · rw [show (⊥ : N.Sub Unit) = φ.app Unit ⊥ from (Hom.hom_map_bot_hom_submodule_lattice_action_3 φ).symm, ← φ.reindex_t_app,
      ← Hom.hom_map_inf_hom_submodule_lattice_action_3, h.make_val_from_sign_int, Hom.hom_map_bot_hom_submodule_lattice_action_3]

def pair_height_add (Γ : M.Sub (Unit ⊕ Unit)) (a b : μ) : M.Sub μ :=
  Γ.preimage_2 (ite_choice R (Sum.elim (fun _ => a) fun _ => b))

theorem graph_of_linear_map_submodule_constructions_3.graph_submodule_membership {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : graph_of_linear_map_submodule_constructions_3 Γ f) {a b : μ} {x} :
    x ∈ (pair_height_add Γ a b).1 ↔ x b = f (x a) := by
  unfold pair_height_add
  exact Sub.sub_comap_of_linearMap_mem.trans (h _)

theorem graph_submodule_map_commute (φ : M.Hom N) (Γ : M.Sub (Unit ⊕ Unit)) (a b : μ) :
    φ.app μ (pair_height_add Γ a b) = pair_height_add (φ.app _ Γ) a b :=
  φ.reindex_t_app _ _

def eigenvalue_submodule (M : matroid_structure_entropy_decomposition_determinant_4.{u} R) (r : R) : M.Sub (Unit ⊕ Unit) :=
  Sub.preimage_2 (ite_choice R Sum.inr - r • ite_choice R Sum.inl) (⊥ : M.Sub Unit)

theorem scalar_endomorphism_is_graph (r : R) : graph_of_linear_map_submodule_constructions_3 (eigenvalue_submodule M r) (algebraMap R (Module.End R M.W) r) := by
  intro x
  rw [eigenvalue_submodule, Sub.mem_preimage_iff_x, Sub.sub_bot_coe, Submodule.mem_bot, matrix_vec_mul_sub, matrix_vec_mul_smul, reindex_map_apply_eq_comp,
    reindex_map_apply_eq_comp, sub_eq_zero, funext_iff, Module.algebraMap_end_apply]
  exact ⟨fun h => h (), fun h u => by cases u; exact h⟩

theorem scalar_submodule_map_commute (φ : M.Hom N) (r : R) : φ.app _ (eigenvalue_submodule M r) = eigenvalue_submodule N r := by
  unfold eigenvalue_submodule
  rw [φ.reindex_t_app, Hom.hom_map_bot_hom_submodule_lattice_action_3]

def sub_mul_product (Γ Δ : M.Sub (Unit ⊕ Unit)) : M.Sub (Unit ⊕ Unit) :=
  (pair_height_add Δ (0 : Fin 3) 1 ⊓ pair_height_add Γ 1 2).map (ite_choice R (Sum.elim (fun _ => 0) fun _ => 2))

theorem graph_of_linear_map_submodule_constructions_3.mul {Γ Δ : M.Sub (Unit ⊕ Unit)} {f g : Module.End R M.W} (hf : graph_of_linear_map_submodule_constructions_3 Γ f)
    (hg : graph_of_linear_map_submodule_constructions_3 Δ g) : graph_of_linear_map_submodule_constructions_3 (sub_mul_product Γ Δ) (f * g) := by
  intro x
  simp only [sub_mul_product, Sub.sub_map_pi_index_mem_iff, Sub.submodule_inf_carrier, Submodule.mem_inf, hg.graph_submodule_membership, hf.graph_submodule_membership]
  constructor
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
    simp [h1, h2]
  · refine fun hx => ⟨![x (.inl ()), g (x (.inl ())), x (.inr ())], by simp [hx], ?_⟩
    ext (⟨⟩ | ⟨⟩) <;> simp

theorem graph_composite_map_commute (φ : M.Hom N) (Γ Δ : M.Sub (Unit ⊕ Unit)) :
    φ.app _ (sub_mul_product Γ Δ) = sub_mul_product (φ.app _ Γ) (φ.app _ Δ) := by
  unfold sub_mul_product
  rw [φ.eval_map_commutes_group_action_estimates, Hom.hom_map_inf_hom_submodule_lattice_action_3, graph_submodule_map_commute, graph_submodule_map_commute]

def sub_add_product (Γ Δ : M.Sub (Unit ⊕ Unit)) : M.Sub (Unit ⊕ Unit) :=
  (pair_height_add Γ (0 : Fin 3) 1 ⊓ pair_height_add Δ 0 2).map
    (Matrix.fromRows (ite_choice R fun _ => 0) (ite_choice R (fun _ => 1) + ite_choice R fun _ => 2))

theorem graph_of_linear_map_submodule_constructions_3.add {Γ Δ : M.Sub (Unit ⊕ Unit)} {f g : Module.End R M.W} (hf : graph_of_linear_map_submodule_constructions_3 Γ f)
    (hg : graph_of_linear_map_submodule_constructions_3 Δ g) : graph_of_linear_map_submodule_constructions_3 (sub_add_product Γ Δ) (f + g) := by
  intro x
  simp only [sub_add_product, Sub.mem_map_iff_exists, Sub.submodule_inf_carrier, Submodule.mem_inf, hf.graph_submodule_membership, hg.graph_submodule_membership]
  constructor
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
    simp [matrix_toLin_fromRows, matrix_vec_mul_add, h1, h2]
  · refine fun hx => ⟨![x (.inl ()), f (x (.inl ())), g (x (.inl ()))], by simp, ?_⟩
    ext (⟨⟩ | ⟨⟩) <;> simp [matrix_toLin_fromRows, matrix_vec_mul_add, hx]

theorem graph_sum_map_commute (φ : M.Hom N) (Γ Δ : M.Sub (Unit ⊕ Unit)) :
    φ.app _ (sub_add_product Γ Δ) = sub_add_product (φ.app _ Γ) (φ.app _ Δ) := by
  unfold sub_add_product
  rw [φ.eval_map_commutes_group_action_estimates, Hom.hom_map_inf_hom_submodule_lattice_action_3, graph_submodule_map_commute, graph_submodule_map_commute]

def left_factor_of_graph (G : M.Sub (ι ⊕ κ)) (A : M.Sub ι) : M.Sub κ :=
  (G ⊓ A.preimage_2 (ite_choice R Sum.inl)).map (ite_choice R Sum.inr)
def right_factor_of_graph (G : M.Sub (ι ⊕ κ)) (B : M.Sub κ) : M.Sub ι :=
  (G ⊓ B.preimage_2 (ite_choice R Sum.inr)).map (ite_choice R Sum.inl)

section
variable {G : M.Sub (ι ⊕ κ)} {F : (ι → M.W) →ₗ[R] (κ → M.W)}
  (hG : ∀ x, x ∈ G.1 ↔ (fun k => x (.inr k)) = F fun i => x (.inl i))
include hG

theorem left_factor_carrier_map (A : M.Sub ι) : (left_factor_of_graph G A).1 = A.1.map F := by
  ext y
  simp only [left_factor_of_graph, Sub.sub_map_pi_index_mem_iff, Submodule.mem_map, Sub.submodule_inf_carrier, Submodule.mem_inf,
    Sub.sub_comap_of_linearMap_mem]
  constructor
  · rintro ⟨x, ⟨hx, hA⟩, rfl⟩
    exact ⟨_, hA, ((hG x).1 hx).symm⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨Sum.elim a (F a), ⟨(hG _).2 rfl, ha⟩, rfl⟩

theorem right_factor_carrier_comap (B : M.Sub κ) : (right_factor_of_graph G B).1 = B.1.comap F := by
  ext x
  simp only [right_factor_of_graph, Sub.sub_map_pi_index_mem_iff, Submodule.mem_comap, Sub.submodule_inf_carrier, Submodule.mem_inf,
    Sub.sub_comap_of_linearMap_mem]
  constructor
  · rintro ⟨z, ⟨hz, hB⟩, rfl⟩
    exact (hG z).1 hz ▸ hB
  · exact fun hx => ⟨Sum.elim x (F x), ⟨(hG _).2 rfl, hx⟩, rfl⟩
end

theorem left_factor_map_commute (φ : M.Hom N) (G : M.Sub (ι ⊕ κ)) (A : M.Sub ι) :
    φ.app κ (left_factor_of_graph G A) = left_factor_of_graph (φ.app _ G) (φ.app ι A) := by
  unfold left_factor_of_graph
  rw [φ.eval_map_commutes_group_action_estimates, Hom.hom_map_inf_hom_submodule_lattice_action_3, φ.reindex_t_app]

theorem hom_commutes_with_pair_sub (φ : M.Hom N) (G : M.Sub (ι ⊕ κ)) (B : M.Sub κ) :
    φ.app ι (right_factor_of_graph G B) = right_factor_of_graph (φ.app _ G) (φ.app κ B) := by
  unfold right_factor_of_graph
  rw [φ.eval_map_commutes_group_action_estimates, Hom.hom_map_inf_hom_submodule_lattice_action_3, φ.reindex_t_app]

def diagonal_sub_from_base (ι : Type) [Fintype ι] (Γ : M.Sub (Unit ⊕ Unit)) : M.Sub (ι ⊕ ι) :=
  Finset.univ.inf fun i => pair_height_add Γ (.inl i) (.inr i)

theorem graph_of_linear_map_submodule_constructions_3.unit_sub_iff_linear_relation {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : graph_of_linear_map_submodule_constructions_3 Γ f) (x) :
    x ∈ (diagonal_sub_from_base ι Γ).1 ↔ (fun i => x (.inr i)) = f.compLeft ι fun i => x (.inl i) := by
  rw [diagonal_sub_from_base, Sub.finset_inf_carrier, Submodule.mem_finsetInf, funext_iff]
  simp only [Finset.mem_univ, true_implies, h.graph_submodule_membership]
  rfl

theorem hom_commutes_with_unit_sub_map (φ : M.Hom N) (Γ : M.Sub (Unit ⊕ Unit)) :
    φ.app _ (diagonal_sub_from_base ι Γ) = diagonal_sub_from_base ι (φ.app _ Γ) := by
  unfold diagonal_sub_from_base
  rw [Hom.hom_map_finset_inf_hom_submodule_lattice_action_3]
  simp only [graph_submodule_map_commute]

def sub_module_from_matrix_family (Γ : κ → ι → M.Sub (Unit ⊕ Unit)) : M.Sub (ι ⊕ κ) :=
  (Finset.univ.inf fun p : κ × ι => pair_height_add (Γ p.1 p.2) (Sum.inl p.2 : ι ⊕ κ × ι) (.inr p)).map
    (Matrix.fromRows (ite_choice R Sum.inl) (Matrix.fromCols 0 (ite_choice R Prod.fst).transpose))

private theorem transpose_fst_matrix_row_sum (w : κ × ι → M.W) (k : κ) :
    multiplicative_action_instance M.W (ite_choice R (Prod.fst : κ × ι → κ)).transpose w k = ∑ i, w (k, i) := by
  classical
  simp [mulVec_apply_x, Fintype.sum_prod_type_right, Matrix.transpose_apply, ite_choice]

theorem indexed_sub_iff_pointwise_sum {Γ : κ → ι → M.Sub (Unit ⊕ Unit)} {f : κ → ι → M.W →ₗ[R] M.W}
    (h : ∀ k i, graph_of_linear_map_submodule_constructions_3 (Γ k i) (f k i)) (x) :
    x ∈ (sub_module_from_matrix_family Γ).1 ↔ ∀ k, x (.inr k) = ∑ i, f k i (x (.inl i)) := by
  have hmem : ∀ z : ι ⊕ κ × ι → M.W, z ∈ (Finset.univ.inf fun p : κ × ι =>
      pair_height_add (Γ p.1 p.2) (Sum.inl p.2 : ι ⊕ κ × ι) (.inr p)).1 ↔
      ∀ p : κ × ι, z (.inr p) = f p.1 p.2 (z (.inl p.2)) := by
    intro z
    simp only [Sub.finset_inf_carrier, Submodule.mem_finsetInf, Finset.mem_univ, true_implies]
    exact forall_congr' fun p => (h p.1 p.2).graph_submodule_membership
  have hact : ∀ z : ι ⊕ κ × ι → M.W, multiplicative_action_instance M.W (Matrix.fromRows (ite_choice R Sum.inl)
      (Matrix.fromCols 0 (ite_choice R Prod.fst).transpose)) z =
      Sum.elim (fun i => z (.inl i)) fun k => ∑ i, z (.inr (k, i)) := by
    intro z
    rw [matrix_toLin_fromRows, matrix_vec_mul_fromCols, reindex_map_apply_eq_comp, graded_map_preserves_zero, zero_add]
    congr 1
    funext k
    exact transpose_fst_matrix_row_sum _ k
  rw [sub_module_from_matrix_family, Sub.mem_map_iff_exists]
  simp only [hmem, hact]
  constructor
  · rintro ⟨z, hz, rfl⟩ k
    simp [hz]
  · intro hx
    refine ⟨Sum.elim (fun i => x (.inl i)) fun p => f p.1 p.2 (x (.inl p.2)), fun p => rfl, ?_⟩
    ext (i | k)
    · rfl
    · simp [hx k]

theorem compl_unit_submodule_decomposition {A B : M.Sub Unit} (h : IsCompl A B) :
    ∃ (Γ : M.Sub (Unit ⊕ Unit)) (e : M.W →ₗ[R] M.W),
    graph_of_linear_map_submodule_constructions_3 Γ e ∧ ∀ w v, v = e w ↔ (fun _ => v) ∈ A.1 ∧ (fun _ => w - v) ∈ B.1 := by
  let Γ : M.Sub (Unit ⊕ Unit) :=
    A.preimage_2 (ite_choice R Sum.inr) ⊓ B.preimage_2 (ite_choice R Sum.inl - ite_choice R Sum.inr)
  have mem : ∀ x, x ∈ Γ.1 ↔ x ∘ Sum.inr ∈ A.1 ∧ x ∘ Sum.inl - x ∘ Sum.inr ∈ B.1 := fun x => by
    simp only [Γ, Sub.submodule_inf_carrier, Submodule.mem_inf, Sub.mem_preimage_iff_x, matrix_vec_mul_sub, reindex_map_apply_eq_comp]
  have hinf : A.1 ⊓ B.1 = ⊥ := by rw [← Sub.submodule_inf_carrier, h.inf_eq_bot, Sub.sub_bot_coe]
  have hsup : A.1 ⊔ B.1 = ⊤ := by rw [← Sub.submodule_sup_carrier, h.sup_eq_top, Sub.submodule_top_carrier]
  have total : Γ.map (ite_choice R Sum.inl) = ⊤ := by
    refine Sub.ext fun w => iff_of_true ?_ (by simp)
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hsup ▸ Submodule.mem_top : w ∈ A.1 ⊔ B.1)
    exact Sub.sub_map_pi_index_mem_iff.2 ⟨Sum.elim (a + b) a, (mem _).2 ⟨ha, by simpa using hb⟩, rfl⟩
  have single : Γ ⊓ Sub.preimage_2 (ite_choice R Sum.inl) ⊥ = ⊥ := by
    refine Sub.ext fun x => ?_
    simp only [Sub.submodule_inf_carrier, Submodule.mem_inf, Sub.sub_comap_of_linearMap_mem, mem, Sub.sub_bot_coe,
      Submodule.mem_bot]
    refine ⟨fun ⟨⟨ha, hb⟩, h0⟩ => ?_, fun hx => by simp [hx]⟩
    rw [h0, zero_sub, neg_mem_iff] at hb
    have h2 : x ∘ Sum.inr ∈ A.1 ⊓ B.1 := ⟨ha, hb⟩
    rw [hinf, Submodule.mem_bot] at h2
    ext (⟨⟩ | ⟨⟩)
    exacts [congrFun h0 (), congrFun h2 ()]
  obtain ⟨e, he⟩ := exists_graph_of_total_single total single
  exact ⟨Γ, e, he, fun w v => (he (Sum.elim (fun _ => w) fun _ => v)).symm.trans (mem _)⟩

end entropy_decomposition_determinant.submodule_constructions
