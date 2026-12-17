module

public import Proofs.submodule_relation_props

@[expose] public section

open Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.submodule_rank_support
universe u
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub finite_strict_complete_distance

section Elements
variable {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_4.{u} R} {ι : Type} [Fintype ι]

theorem monotone_in_sub_submodule_rank_support (f : M.algEndoSubalgebra) {A B : M.Sub ι} (h : A ≤ B) : A.sub_map_by_endomorphism f ≤ B.sub_map_by_endomorphism f :=
  (matroid_structure_entropy_decomposition_determinant_4.Sub.gc_map_comap_algEndo f).monotone_l h

theorem annihilator_neg_eq (f : M.algEndoSubalgebra) (A : M.Sub ι) : A.sub_map_by_endomorphism (-f) = A.sub_map_by_endomorphism f := by
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun y => ?_
  simp only [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_algEndo]
  constructor <;> rintro ⟨x, hx, rfl⟩ <;> exact ⟨-x, A.1.neg_mem hx, by funext i; simp⟩

theorem top_seminorm_mul_le_fst (f g : M.algEndoSubalgebra) :
    (⊤ : M.Sub ι).sub_map_by_endomorphism (f * g) ≤ (⊤ : M.Sub ι).sub_map_by_endomorphism f :=
  (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism_mul f g ⊤).trans_le (monotone_in_sub_submodule_rank_support f le_top)

theorem annihilator_top_eq_bot_iff {f : M.algEndoSubalgebra} : (⊤ : M.Sub Unit).sub_map_by_endomorphism f = ⊥ ↔ f = 0 := by
  refine ⟨fun h => Subtype.ext (LinearMap.ext fun w => ?_), fun h => h ▸ matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism_zero _⟩
  have hw :=
    matroid_structure_entropy_decomposition_determinant_4.Sub.sub_le_iff_mem.1 h.le _ (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_algEndo.2 ⟨fun _ : Unit => w, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_top_submodule_lattice_operations_2 _, rfl⟩)
  exact congrFun (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_bot_iff_x.1 hw) ()

theorem annihilator_top_pow_relation (f : M.algEndoSubalgebra) :
    (⊤ : M.Sub ι).sub_map_by_endomorphism f = ((⊤ : M.Sub Unit).sub_map_by_endomorphism f).pow ι := by
  simpa using matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_commutativity (ι := ι) f ⊤

theorem idempotent_annihilator_fixes {e : M.algEndoSubalgebra} (he : e * e = e) {x : ι → M.W}
    (hx : x ∈ ((⊤ : M.Sub ι).sub_map_by_endomorphism e).1) (i : ι) : e.1 (x i) = x i := by
  obtain ⟨y, -, rfl⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_algEndo.1 hx
  exact LinearMap.congr_fun (congrArg Subtype.val he) (y i)

theorem orthogonal_annihilator_vanishes {e e' : M.algEndoSubalgebra} (h : e * e' = 0) {x : ι → M.W}
    (hx : x ∈ ((⊤ : M.Sub ι).sub_map_by_endomorphism e').1) (i : ι) : e.1 (x i) = 0 := by
  obtain ⟨y, -, rfl⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_algEndo.1 hx
  exact LinearMap.congr_fun (congrArg Subtype.val h) (y i)

theorem orthogonal_idempotent_annihilator_decomp {e e' : M.algEndoSubalgebra} (he : e * e = e) (coroot_commutes_with_other_e : e' * e' = e') (h : e * e' = 0)
    (h' : e' * e = 0) :
    (⊤ : M.Sub ι).sub_map_by_endomorphism (e + e') = (⊤ : M.Sub ι).sub_map_by_endomorphism e ⊔ (⊤ : M.Sub ι).sub_map_by_endomorphism e' ∧
      (⊤ : M.Sub ι).sub_map_by_endomorphism e ⊓ (⊤ : M.Sub ι).sub_map_by_endomorphism e' = ⊥ := by
  refine ⟨le_antisymm (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism_add_le _ _ _) (sup_le ?_ ?_), eq_bot_iff.2 ?_⟩ <;>
    refine matroid_structure_entropy_decomposition_determinant_4.Sub.sub_le_iff_mem.2 fun x hx => ?_
  · exact matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_algEndo.2 ⟨x, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_top_submodule_lattice_operations_2 _, funext fun i => by
      simp [idempotent_annihilator_fixes he hx, orthogonal_annihilator_vanishes h' hx]⟩
  · exact matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_algEndo.2 ⟨x, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_top_submodule_lattice_operations_2 _, funext fun i => by
      simp [idempotent_annihilator_fixes coroot_commutes_with_other_e hx, orthogonal_annihilator_vanishes h hx]⟩
  · rw [matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_inf_membership] at hx
    exact matroid_structure_entropy_decomposition_determinant_4.Sub.mem_bot_iff_x.2 (funext fun i =>
      (idempotent_annihilator_fixes he hx.1 i).symm.trans (orthogonal_annihilator_vanishes h hx.2 i))

theorem map_inf_comap_eq_bot {f : M.algEndoSubalgebra} (hf : Function.Injective f.1) (A : M.Sub ι) :
    A ⊓ sub_comap_by_endomorphism f ⊥ = ⊥ := by
  refine eq_bot_iff.2 (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_le_iff_mem.2 fun x hx => matroid_structure_entropy_decomposition_determinant_4.Sub.mem_bot_iff_x.2 (funext fun i => hf ?_))
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_inf_membership, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_comap_algEndo, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_bot_iff_x] at hx
  simpa using congrFun hx.2 i

theorem graph_of_linear_map_submodule_rank_support (Γ : M.Sub (Unit ⊕ Unit)) (total : ∀ w, ∃ x ∈ Γ.1, x (.inl ()) = w)
    (single : ∀ x ∈ Γ.1, x (.inl ()) = 0 → x (.inr ()) = 0) :
    ∃ f : M.algEndoSubalgebra, ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f.1 (x (.inl ())) := by
  have uniq : ∀ x ∈ Γ.1, ∀ y ∈ Γ.1, x (.inl ()) = y (.inl ()) → x (.inr ()) = y (.inr ()) :=
    fun x hx y hy hxy => by simpa [sub_eq_zero] using single _ (Γ.1.sub_mem hx hy) (by simp [hxy])
  choose c hc h_aeval_eq_submodule using total
  let g : M.W →ₗ[R] M.W :=
    { toFun := fun w => c w (.inr ())
      map_add' := fun a b => by
        simpa using uniq _ (hc (a + b)) _ (Γ.1.add_mem (hc a) (hc b)) (by simp [h_aeval_eq_submodule])
      map_smul' := fun r a => by
        simpa using uniq _ (hc (r • a)) _ (Γ.1.smul_mem r (hc a)) (by simp [h_aeval_eq_submodule]) }
  have key : ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = g (x (.inl ())) := fun x =>
    ⟨fun hx => uniq x hx _ (hc _) (h_aeval_eq_submodule _).symm, fun hx => by
      convert hc (x (.inl ()))
      ext (⟨⟨⟩⟩ | ⟨⟨⟩⟩)
      exacts [(h_aeval_eq_submodule _).symm, hx]⟩
  exact ⟨⟨g, Γ.1, Γ.2, key⟩, key⟩

theorem graph_inl_map_top (f : M.algEndoSubalgebra) : (section_agrees_on_neighborhood f).map (ite_choice R Sum.inl) = (⊤ : M.Sub Unit) := by
  refine eq_top_iff.2 (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_le_iff_mem.2 fun y _ =>
    matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_pi_index_mem_iff.2 ⟨Sum.elim y fun _ => f.1 (y ()), matroid_structure_entropy_decomposition_determinant_4.mem_affine_chart_iff.2 rfl, rfl⟩)

theorem graph_intersect_inl_map (f g : M.algEndoSubalgebra) :
    (section_agrees_on_neighborhood f ⊓ section_agrees_on_neighborhood g).map (ite_choice R Sum.inl) = (⊥ : M.Sub Unit).sub_comap_by_endomorphism (f - g) := by
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun y => ?_
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_pi_index_mem_iff, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_comap_algEndo, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_bot_iff_x]
  simp only [matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_inf_membership, matroid_structure_entropy_decomposition_determinant_4.mem_affine_chart_iff]
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    exact funext fun _ => show f.1 _ - g.1 _ = 0 from sub_eq_zero.2 (h1.symm.trans h2)
  · exact fun hy => ⟨Sum.elim y fun _ => f.1 (y ()), ⟨rfl, sub_eq_zero.1 (congrFun hy ())⟩, rfl⟩
end Elements

section section_name_80
variable {R : Type} [CommRing R] {M : finite_strict_complete_distance.{u} R} {ι : Type} [Fintype ι]

theorem rank_sup_le_sum (A B : M.Sub ι) : theta_log_map (A ⊔ B) ≤ theta_log_map A + theta_log_map B := by
  linarith [rank_modular_law_matroid_filtration_valuation A B, rank_nonneg_matrix_rank_submodule (A ⊓ B)]

theorem rank_annihilator_le_rank (f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) (S : M.Sub ι) : theta_log_map (M := M) (S.sub_map_by_endomorphism f) ≤ theta_log_map S := by
  linarith [rank_decompose_via_hom f S, rank_nonneg_matrix_rank_submodule (S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_by_endomorphism f ⊥)]

theorem rank_annihilator_injective_eq {f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} (hf : Function.Injective f.1) (S : M.Sub ι) :
    theta_log_map (M := M) (S.sub_map_by_endomorphism f) = theta_log_map S := by
  simpa [map_inf_comap_eq_bot hf, rank_bot_zero] using (rank_decompose_via_hom f S).symm

theorem rank_graph_map_eq_rank {f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} {G : M.Sub (Unit ⊕ Unit)} (h : G ≤ section_agrees_on_neighborhood f) :
    theta_log_map (G.map (ite_choice R Sum.inl) : M.Sub Unit) = theta_log_map G := by
  have hk : G ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (ite_choice R Sum.inl) (⊥ : M.Sub Unit) = ⊥ := by
    refine eq_bot_iff.2 (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_le_iff_mem.2 fun x hx => matroid_structure_entropy_decomposition_determinant_4.Sub.mem_bot_iff_x.2 ?_)
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_inf_membership, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_of_linearMap_mem, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_bot_iff_x] at hx
    have h0 : x (.inl ()) = 0 := congrFun hx.2 ()
    have h1 := matroid_structure_entropy_decomposition_determinant_4.mem_affine_chart_iff.1 (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_le_iff_mem.1 h _ hx.1)
    ext (⟨⟨⟩⟩ | ⟨⟨⟩⟩) <;> simp [h1, h0]
  rw [rank_map_decomposition (ite_choice R Sum.inl) G, hk, rank_bot_zero, add_zero]

theorem rank_graph_full (f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) : theta_log_map (M := M) (section_agrees_on_neighborhood f) = M.lift_sum_formula := by
  rw [← rank_graph_map_eq_rank (le_refl (section_agrees_on_neighborhood f)), graph_inl_map_top]
  rfl

theorem full_rank_graph_is_linear_map (Γ : M.Sub (Unit ⊕ Unit)) (h₁ : theta_log_map (Γ.map (ite_choice R Sum.inl) : M.Sub Unit) = M.lift_sum_formula)
    (h₂ : theta_log_map Γ = M.lift_sum_formula) : ∃ f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra, ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f.1 (x (.inl ())) := by
  have existence_of_differentiable_determinant_function : Γ ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (ite_choice R Sum.inl) (⊥ : M.Sub Unit) = ⊥ :=
    (rank_antisymm_matroid_filtration_valuation_3 bot_le (by rw [rank_bot_zero]; linarith [rank_map_decomposition (ite_choice R Sum.inl) Γ])).symm
  refine graph_of_linear_map_submodule_rank_support (M := M.tomatroid_structure_entropy_decomposition_determinant_4) Γ (fun w => ?_) (fun x hx h0 => ?_)
  · obtain ⟨x, hx, hxw⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_pi_index_mem_iff.1 (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_le_iff_mem.1
      (rank_antisymm_matroid_filtration_valuation_3 le_top h₁.ge).ge _ (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_top_submodule_lattice_operations_2 fun _ : Unit => w))
    exact ⟨x, hx, congrFun hxw ()⟩
  · have hx' := matroid_structure_entropy_decomposition_determinant_4.Sub.sub_le_iff_mem.1 existence_of_differentiable_determinant_function.le x
      (matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_inf_membership.2 ⟨hx, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_of_linearMap_mem.2 (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_bot_iff_x.2 (funext fun _ => h0))⟩)
    exact congrFun (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_bot_iff_x.1 hx') _

theorem pairing_on_unit_sum_eq_two_norm (f g : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) : valued_lattice.D1_lt_d (L := M.Sub (Unit ⊕ Unit)) (section_agrees_on_neighborhood f) (section_agrees_on_neighborhood g) =
    2 * theta_log_map ((⊤ : M.Sub Unit).sub_map_by_endomorphism (f - g) : M.Sub Unit) := by
  have hA := graph_intersect_inl_map f g ▸ rank_graph_map_eq_rank (G := section_agrees_on_neighborhood f ⊓ section_agrees_on_neighborhood g) inf_le_left
  have hk := rank_decompose_via_hom (f - g) (⊤ : M.Sub Unit)
  rw [top_inf_eq] at hk
  have hm : theta_log_map (⊤ : M.Sub Unit) = M.lift_sum_formula := rfl
  rw [valued_lattice.D1_lt_d, val_unfold, val_unfold]
  linarith [rank_modular_law_matroid_filtration_valuation (section_agrees_on_neighborhood f) (section_agrees_on_neighborhood g), rank_graph_full f, rank_graph_full g]

theorem pairing_bound_by_card_norm (f g : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) (S : M.Sub ι) :
    valued_lattice.rel (S.sub_map_by_endomorphism f : M.Sub ι) (S.sub_map_by_endomorphism g) ≤
    Fintype.card ι * theta_log_map ((⊤ : M.Sub Unit).sub_map_by_endomorphism (f - g) : M.Sub Unit) := by
  have hAB : (S.sub_map_by_endomorphism f : M.Sub ι) ≤ S.sub_map_by_endomorphism g ⊔ (⊤ : M.Sub ι).sub_map_by_endomorphism (f - g) := by
    simpa using (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism_add_le g (f - g) S).trans (sup_le_sup_left (monotone_in_sub_submodule_rank_support _ le_top) _)
  have hC := sub_measure_pow_scaling (M := M) (ι := ι) ((⊤ : M.Sub Unit).sub_map_by_endomorphism (f - g))
  rw [← annihilator_top_pow_relation] at hC
  rw [valued_lattice.rel, val_unfold, val_unfold]
  linarith [rank_modular_law_matroid_filtration_valuation (S.sub_map_by_endomorphism f : M.Sub ι) (S.sub_map_by_endomorphism g), rank_monotone_in_naturals (sup_le hAB le_sup_left),
    rank_sup_le_sum (S.sub_map_by_endomorphism g : M.Sub ι) ((⊤ : M.Sub ι).sub_map_by_endomorphism (f - g))]

theorem existence_of_phi_good_function_structure (f : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra)
    (h : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, theta_log_map (Sub.sub_map_by_endomorphism (f m - f n) (⊤ : M.Sub Unit)) < ε) :
    ∃ g : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra,
      Tendsto (fun n => theta_log_map (Sub.sub_map_by_endomorphism (f n - g) (⊤ : M.Sub Unit))) atTop (𝓝 0) := by
  obtain ⟨Γ, hΓ⟩ := valued_lattice.existence_of_phi_good_function_structure (fun n => (section_agrees_on_neighborhood (f n) : M.Sub (Unit ⊕ Unit))) fun ε hε => by
    obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε)
    exact ⟨N, fun m hm n hn => by simp only [pairing_on_unit_sum_eq_two_norm]; linarith [hN m hm n hn]⟩
  have hm : theta_log_map (⊤ : M.Sub Unit) = M.lift_sum_formula := rfl
  have hd : ∀ n, |M.lift_sum_formula - theta_log_map Γ| ≤ valued_lattice.D1_lt_d (L := M.Sub (Unit ⊕ Unit)) (section_agrees_on_neighborhood (f n)) Γ :=
    fun n => by simpa [val_unfold, rank_graph_full] using valued_lattice.abs_val_diff_le_dist_modular_lattice_metric_3 (section_agrees_on_neighborhood (f n)) Γ
  have hd' : ∀ n, M.lift_sum_formula - theta_log_map (Γ.map (ite_choice R Sum.inl) : M.Sub Unit) ≤
      valued_lattice.D1_lt_d (L := M.Sub (Unit ⊕ Unit)) (section_agrees_on_neighborhood (f n)) Γ := fun n => by
    have h1 := relation_measure_map_le (ite_choice R Sum.inl) (section_agrees_on_neighborhood (f n)) Γ
    rw [graph_inl_map_top, dist_of_le le_top] at h1
    linarith
  have e₂ : theta_log_map Γ = M.lift_sum_formula := by linarith [abs_nonpos_iff.1 (ge_of_tendsto' hΓ hd)]
  have e₁ : theta_log_map (Γ.map (ite_choice R Sum.inl) : M.Sub Unit) = M.lift_sum_formula :=
    le_antisymm (rank_monotone_in_naturals le_top) (by linarith [ge_of_tendsto' hΓ hd'])
  obtain ⟨g, hg⟩ := full_rank_graph_is_linear_map Γ e₁ e₂
  have h_unit_graph_eq_gamma : section_agrees_on_neighborhood g = Γ := matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun x => by rw [matroid_structure_entropy_decomposition_determinant_4.mem_affine_chart_iff, hg]
  exact ⟨g, by simpa [← h_unit_graph_eq_gamma, pairing_on_unit_sum_eq_two_norm] using hΓ.div_const 2⟩
end section_name_80

end entropy_decomposition_determinant.submodule_rank_support
