module

public import Proofs.submodule_relation_properties_2

@[expose] public section

open Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.submodule_rank_support
universe u
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub finite_strict_complete_distance

section Elements
variable {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_2.{u} R} {ι : Type} [Fintype ι]

theorem sub_map_le_of_le (f : M.algEndoSubalgebra) {A B : M.Sub ι} (h : A ≤ B) : A.map_algEndo f ≤ B.map_algEndo f :=
  (gc_map_comap_algEndo f).monotone_l h

theorem sub_map_neg (f : M.algEndoSubalgebra) (A : M.Sub ι) : A.map_algEndo (-f) = A.map_algEndo f := by
  have le : ∀ g : M.algEndoSubalgebra, A.map_algEndo (-g) ≤ A.map_algEndo g := by
    rintro g _ ⟨x, hx, rfl⟩
    exact (A.map_algEndo g).1.neg_mem ⟨x, hx, rfl⟩
  exact le_antisymm (le f) (by simpa using le (-f))

theorem support_product_le_left (f g : M.algEndoSubalgebra) : (⊤ : M.Sub ι).map_algEndo (f * g) ≤ (⊤ : M.Sub ι).map_algEndo f := by
  rw [map_algEndo_mul]
  exact sub_map_le_of_le f le_top

theorem sub_map_top_iff_eq_zero {f : M.algEndoSubalgebra} : (⊤ : M.Sub Unit).map_algEndo f = ⊥ ↔ f = 0 := by
  refine ⟨fun h => Subtype.ext (LinearMap.ext fun w => ?_), fun h => h ▸ map_algEndo_zero ⊤⟩
  exact congrFun (mem_submodule_bot_iff.1 (h.le ⟨fun _ => w, trivial, rfl⟩)) ()

theorem support_pow_relation (f : M.algEndoSubalgebra) : (⊤ : M.Sub ι).map_algEndo f = ((⊤ : M.Sub Unit).map_algEndo f).pow ι := by
  rw [← sub_pow_commute_with_idempotent, submodule_unit_pow_top]

theorem idempotent_fixes_support {e : M.algEndoSubalgebra} (he : e * e = e) {x : ι → M.W} (hx : x ∈ ((⊤ : M.Sub ι).map_algEndo e).1)
    (i : ι) : e.1 (x i) = x i := by
  obtain ⟨y, -, rfl⟩ := hx
  exact LinearMap.congr_fun (congrArg Subtype.val he) (y i)

theorem orthogonal_annihilates_support {e e' : M.algEndoSubalgebra} (h : e * e' = 0) {x : ι → M.W}
    (hx : x ∈ ((⊤ : M.Sub ι).map_algEndo e').1) (i : ι) : e.1 (x i) = 0 := by
  obtain ⟨y, -, rfl⟩ := hx
  exact LinearMap.congr_fun (congrArg Subtype.val h) (y i)

theorem orthogonal_idempotent_support_decomposition {e e' : M.algEndoSubalgebra} (he : e * e = e) (coroot_commutes_with_other_e : e' * e' = e') (h : e * e' = 0)
    (h' : e' * e = 0) : (⊤ : M.Sub ι).map_algEndo (e + e') = (⊤ : M.Sub ι).map_algEndo e ⊔ (⊤ : M.Sub ι).map_algEndo e' ∧
      (⊤ : M.Sub ι).map_algEndo e ⊓ (⊤ : M.Sub ι).map_algEndo e' = ⊥ := by
  refine ⟨le_antisymm (map_algEndo_add_le e e' ⊤) (sup_le ?_ ?_), bot_unique fun x hx => mem_submodule_bot_iff.2 (funext fun i => ?_)⟩
  · simpa only [add_mul, he, h', add_zero] using support_product_le_left (ι := ι) (e + e') e
  · simpa only [add_mul, coroot_commutes_with_other_e, h, zero_add] using support_product_le_left (ι := ι) (e + e') e'
  · exact (idempotent_fixes_support he hx.1 i).symm.trans (orthogonal_annihilates_support h hx.2 i)

theorem injective_kernel_trivial_intersection {f : M.algEndoSubalgebra} (hf : Function.Injective f.1) (A : M.Sub ι) :
    A ⊓ comap_algEndo f ⊥ = ⊥ :=
  bot_unique fun _ hx => mem_submodule_bot_iff.2 <| funext fun i =>
    hf ((congrFun (mem_submodule_bot_iff.1 (mem_comap_algEndo.1 hx.2)) i).trans (map_zero f.1).symm)

theorem graph_as_function_characterization (Γ : M.Sub (Unit ⊕ Unit)) (total : ∀ w, ∃ x ∈ Γ.1, x (.inl ()) = w)
    (single : ∀ x ∈ Γ.1, x (.inl ()) = 0 → x (.inr ()) = 0) :
    ∃ f : M.algEndoSubalgebra, ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f.1 (x (.inl ())) := by
  choose p mem fst using total
  have value : ∀ x ∈ Γ.1, x (.inr ()) = p (x (.inl ())) (.inr ()) := fun x hx =>
    sub_eq_zero.1 (single _ (Γ.1.sub_mem hx (mem _)) (sub_eq_zero.2 (fst _).symm))
  let f : M.W →ₗ[R] M.W :=
    { toFun w := p w (.inr ())
      map_add' v w := by
        have := value _ (Γ.1.add_mem (mem v) (mem w))
        rw [Pi.add_apply, Pi.add_apply, fst, fst] at this
        exact this.symm
      map_smul' c w := by
        have := value _ (Γ.1.smul_mem c (mem w))
        rw [Pi.smul_apply, Pi.smul_apply, fst] at this
        exact this.symm }
  have graph : ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f (x (.inl ())) := fun x => ⟨value x, fun h => by
    have T_r_determine_point : x = p (x (.inl ())) := funext fun
      | .inl () => (fst _).symm
      | .inr () => h
    exact T_r_determine_point ▸ mem _⟩
  exact ⟨⟨f, Γ.1, Γ.2, graph⟩, graph⟩

theorem graph_map_eq_kernel (f : M.algEndoSubalgebra) : (unit_graph_submodule f).map (pick_element R Sum.inl) = (⊤ : M.Sub Unit) :=
  top_unique fun y _ => sub_map_of_linearMap_mem.2 ⟨Sum.elim y fun _ => f.1 (y ()), mem_graph_iff_cols_eq.2 rfl, rfl⟩

theorem graph_inf_graph_map_eq_kernel_diff (f g : M.algEndoSubalgebra) :
    (unit_graph_submodule f ⊓ unit_graph_submodule g).map (pick_element R Sum.inl) = (⊥ : M.Sub Unit).comap_algEndo (f - g) := by
  refine Sub.ext fun y => sub_map_of_linearMap_mem.trans ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact mem_submodule_bot_iff.2 (funext fun _ => sub_eq_zero.2 ((mem_graph_iff_cols_eq.1 hx.1).symm.trans (mem_graph_iff_cols_eq.1 hx.2)))
  · exact ⟨Sum.elim y fun _ => f.1 (y ()), ⟨mem_graph_iff_cols_eq.2 rfl, mem_graph_iff_cols_eq.2
      (sub_eq_zero.1 (congrFun (mem_submodule_bot_iff.1 (mem_comap_algEndo.1 hy)) ()))⟩, rfl⟩
end Elements

section section_name_17
variable {R : Type} [CommRing R] {M : finite_strict_complete_distance.{u} R} {ι : Type} [Fintype ι]

theorem rank_sup_le_sum (A B : M.Sub ι) : log_cubed_bound (A ⊔ B) ≤ log_cubed_bound A + log_cubed_bound B := by
  linarith [modular_law A B, rank_nonneg_matrix_rank_submodule (A ⊓ B)]

theorem rank_comap_le_rank (f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) (S : M.Sub ι) : log_cubed_bound (M := M) (S.map_algEndo f) ≤ log_cubed_bound S := by
  linarith [entropy_comap_add f S, rank_nonneg_matrix_rank_submodule (M := M) (S ⊓ comap_algEndo f ⊥)]

theorem rank_comap_eq_of_injective {f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} (hf : Function.Injective f.1) (S : M.Sub ι) :
    log_cubed_bound (M := M) (S.map_algEndo f) = log_cubed_bound S := by
  rw [entropy_comap_add f S, injective_kernel_trivial_intersection hf, val_bot_eq_zero_matroid_filtration_valuation, add_zero]

theorem graph_characterization_via_function (Γ : M.Sub (Unit ⊕ Unit)) (h₁ : log_cubed_bound (Γ.map (pick_element R Sum.inl) : M.Sub Unit) = M.top_val)
    (h₂ : log_cubed_bound Γ = M.top_val) : ∃ f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra, ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f.1 (x (.inl ())) := by
  have surjective_cover : (Γ.map (pick_element R Sum.inl) : M.Sub Unit) = ⊤ := valued_complete_lattice.val_ge_diameter_eq_top (L := M.Sub Unit) h₁.ge
  have split := entropy_map_add_comap (pick_element R (Sum.inl : Unit → Unit ⊕ Unit)) Γ
  have ker : Γ ⊓ Sub.reindex_T (pick_element R Sum.inl) (⊥ : M.Sub Unit) = ⊥ :=
    valued_complete_lattice.val_nonpos_eq_bot (L := M.Sub (Unit ⊕ Unit)) (by rw [val_unfold]; linarith)
  refine graph_as_function_characterization Γ (fun w => ?_) fun x hx h => ?_
  · obtain ⟨x, hx, e⟩ := sub_map_of_linearMap_mem.1 (surjective_cover.ge (top_sub_contains_all fun _ => w))
    exact ⟨x, hx, congrFun e ()⟩
  · exact congrFun (mem_submodule_bot_iff.1 (ker.le ⟨hx, sub_comap_of_linearMap_mem.2 (mem_submodule_bot_iff.2 (funext fun _ => h))⟩)) _

theorem rank_map_inl_eq_rank_of_subgraph {f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} {G : M.Sub (Unit ⊕ Unit)} (h : G ≤ unit_graph_submodule f) :
    log_cubed_bound (G.map (pick_element R Sum.inl) : M.Sub Unit) = log_cubed_bound G := by
  have ker : G ⊓ Sub.reindex_T (pick_element R Sum.inl) (⊥ : M.Sub Unit) = ⊥ := bot_unique fun x hx => by
    have fst : x (.inl ()) = 0 := congrFun (mem_submodule_bot_iff.1 (sub_comap_of_linearMap_mem.1 hx.2)) ()
    refine mem_submodule_bot_iff.2 (funext fun
      | .inl () => fst
      | .inr () => by rw [mem_graph_iff_cols_eq.1 (h hx.1), fst, map_zero]; rfl)
  rw [entropy_map_add_comap (pick_element R (Sum.inl : Unit → Unit ⊕ Unit)) G, ker, val_bot_eq_zero_matroid_filtration_valuation, add_zero]

theorem rank_graph_eq_one (f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) : log_cubed_bound (M := M) (unit_graph_submodule f) = M.top_val := by
  rw [← rank_map_inl_eq_rank_of_subgraph le_rfl, graph_map_eq_kernel, finite_strict_complete_distance.top_val]

theorem distance_graphs_formula (f g : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) : valued_lattice.join_meet_val_diff (L := M.Sub (Unit ⊕ Unit)) (unit_graph_submodule f) (unit_graph_submodule g) =
    2 * log_cubed_bound ((⊤ : M.Sub Unit).map_algEndo (f - g) : M.Sub Unit) := by
  have meet := rank_map_inl_eq_rank_of_subgraph (M := M) (inf_le_left : unit_graph_submodule f ⊓ unit_graph_submodule g ≤ unit_graph_submodule f)
  have val_add_lattice := modular_law (M := M) (unit_graph_submodule f) (unit_graph_submodule g)
  have rank := entropy_comap_add (f - g) (⊤ : M.Sub Unit)
  rw [graph_inf_graph_map_eq_kernel_diff] at meet
  rw [rank_graph_eq_one, rank_graph_eq_one, finite_strict_complete_distance.top_val] at val_add_lattice
  rw [top_inf_eq] at rank
  rw [valued_lattice.join_meet_val_diff, val_unfold, val_unfold]
  linarith

theorem mul_rel_monotone (f g : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) (S : M.Sub ι) : valued_lattice.rel (S.map_algEndo f : M.Sub ι) (S.map_algEndo g) ≤
    Fintype.card ι * log_cubed_bound ((⊤ : M.Sub Unit).map_algEndo (f - g) : M.Sub Unit) := by
  have le : S.map_algEndo f ≤ S.map_algEndo g ⊔ (⊤ : M.Sub ι).map_algEndo (f - g) := by
    have := map_algEndo_add_le g (f - g) S
    rw [add_sub_cancel] at this
    exact this.trans (sup_le_sup_left (sub_map_le_of_le _ le_top) _)
  have := (rank_mono_x (M := M) (sup_le le le_sup_left)).trans (rank_sup_le_sum _ _)
  rw [support_pow_relation, valuation_pow_gamma_ordered_group_construction] at this
  rw [valued_lattice.rel_eq_val_join_sub_val_modular_lattice_metric_2, val_unfold, val_unfold]
  linarith

theorem full_limit_construction (f : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra)
    (h : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, log_cubed_bound (Sub.map_algEndo (f m - f n) (⊤ : M.Sub Unit)) < ε) :
    ∃ g : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra, Tendsto (fun n => log_cubed_bound (Sub.map_algEndo (f n - g) (⊤ : M.Sub Unit))) atTop (𝓝 0) := by
  obtain ⟨Γ, lim⟩ := valued_lattice.full_limit_construction (L := M.Sub (Unit ⊕ Unit)) (fun n => unit_graph_submodule (f n)) fun ε hε =>
    (h _ (half_pos hε)).imp fun N hN m hm n hn => by linarith [distance_graphs_formula (f m) (f n), hN m hm n hn]
  have length : log_cubed_bound Γ = M.top_val := by
    refine (abs_sub_nonpos.1 (ge_of_tendsto' lim fun n => ?_)).symm
    simpa only [val_unfold, rank_graph_eq_one] using valued_lattice.abs_val_diff_le_dist_modular_lattice_metric_2 (L := M.Sub _) (unit_graph_submodule (f n)) Γ
  have surjective_cover : log_cubed_bound (Γ.map (pick_element R Sum.inl) : M.Sub Unit) = M.top_val := by
    refine (abs_sub_nonpos.1 (ge_of_tendsto' lim fun n => le_trans ?_ (rel_map_le_matroid_filtration_valuation (pick_element R Sum.inl) _ Γ))).symm
    rw [graph_map_eq_kernel]
    exact valued_lattice.abs_val_diff_le_dist_modular_lattice_metric_2 (L := M.Sub Unit) ⊤ (Γ.map (pick_element R Sum.inl))
  obtain ⟨g, hg⟩ := graph_characterization_via_function Γ surjective_cover length
  obtain rfl : Γ = unit_graph_submodule g := Sub.ext fun x => (hg x).trans mem_graph_iff_cols_eq.symm
  simp only [distance_graphs_formula] at lim
  exact ⟨g, by simpa using lim.const_mul 2⁻¹⟩
end section_name_17

end entropy_decomposition_determinant.submodule_rank_support
