module

public import Proofs.subspace_relation_distributivity
public import Proofs.glb_finite_approximation

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.submodule_lattice_relation
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub relation_data_indexed_norm_entropy_fiber
variable {C R : Type} {r r' : tagged_rmk C R} (ρ : relation_data_indexed_norm_entropy_fiber r) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem U_le_high_of_finite_family (a : ι → Tag C) (i : ι) : ρ.U (a i) ≤ ρ.high a :=
  Finset.le_sup (f := ρ.U ∘ a) (mem_univ i)
theorem low_bound_le_K_component (b : κ → Tag R) (k : κ) : ρ.low b ≤ ρ.K (b k) :=
  Finset.inf_le (f := ρ.K ∘ b) (mem_univ k)

theorem high_option_elim_eq_sup_submodule_lattice_relation_3 (x : Tag C) (a : ι → Tag C) :
    ρ.high (fun o : Option ι => o.elim x a) = ρ.U x ⊔ ρ.high a :=
  eq_of_forall_ge_iff fun z => by simp [relation_data_indexed_norm_entropy_fiber.high, Option.forall]

theorem low_option_elim_eq_inf_submodule_lattice_relation_3 (x : Tag R) (b : κ → Tag R) :
    ρ.low (fun o : Option κ => o.elim x b) = ρ.K x ⊓ ρ.low b :=
  eq_of_forall_le_iff fun z => by simp [relation_data_indexed_norm_entropy_fiber.low, Option.forall]

theorem high_of_unit_eq_U (x : Tag C) : ρ.high (fun _ : Unit => x) = ρ.U x := by simp [relation_data_indexed_norm_entropy_fiber.high]
theorem low_of_unit_eq_K (x : Tag R) : ρ.low (fun _ : Unit => x) = ρ.K x := by simp [relation_data_indexed_norm_entropy_fiber.low]

theorem U_bound_via_relation {u u₀ : C} (h : r.column_monotone_in_tag u u₀) (c : ℝ) (b : κ → Tag R) :
    ρ.U ⟨u, c⟩ ≤ ρ.U ⟨u₀, c⟩ ⊔ ρ.low b := by
  have e := fun v => rel_high_low_eq_n ρ (fun o : Option Unit => o.elim ⟨v, c⟩ fun _ => ⟨u₀, c⟩) b
  simp only [high_option_elim_eq_sup_submodule_lattice_relation_3, high_of_unit_eq_U] at e
  have hu0 := e u₀
  rw [sup_idem] at hu0
  have h1 := ρ.M.rel_add (A := ρ.U ⟨u, c⟩ ⊔ ρ.U ⟨u₀, c⟩ ⊔ ρ.low b) le_sup_right
    (sup_le_sup_right le_sup_right _)
  rw [ρ.M.rel_sup_right_eq_submodule_relation_properties, ρ.M.rel_sup_right_eq_submodule_relation_properties] at h1
  have h0 : ρ.M.rel (ρ.U ⟨u, c⟩ ⊔ ρ.U ⟨u₀, c⟩ ⊔ ρ.low b) (ρ.U ⟨u₀, c⟩ ⊔ ρ.low b) ≤ 0 := by
    have hf : ρ.M.rel (ρ.U ⟨u₀, c⟩) (ρ.low b) ≠ ⊤ := by rw [hu0]; exact ENNReal.coe_ne_top
    rw [← ENNReal.add_le_add_iff_right hf, zero_add, ← h1, e, hu0]
    exact_mod_cast h b (fun _ : Unit => ⟨u₀, c⟩) (fun _ _ => 1) c
  exact le_sup_left.trans (le_sup_left.trans (ρ.M.strict (le_zero_iff.1 h0)))

theorem K_bound_via_relation {τ t₀ : R} (h : r.row_monotone_in_tag τ t₀) (c : ℝ) (a : ι → Tag C) :
    ρ.K ⟨t₀, c⟩ ⊓ ρ.high a ≤ ρ.K ⟨τ, c⟩ := by
  have e := fun v => rel_high_low_eq_n ρ a fun o : Option Unit => o.elim ⟨v, c⟩ fun _ => ⟨t₀, c⟩
  simp only [low_option_elim_eq_inf_submodule_lattice_relation_3, low_of_unit_eq_K] at e
  have ht := e t₀
  rw [inf_idem] at ht
  have h1 := rel_meet_distributivity (M := ρ.M.todistance_structure_entropy_decomposition_determinant) (ρ.high a) (ρ.K ⟨t₀, c⟩) (ρ.K ⟨τ, c⟩)
  rw [inf_comm (ρ.K ⟨t₀, c⟩)] at h1
  have h0 : ρ.M.rel (ρ.high a ⊓ ρ.K ⟨t₀, c⟩) (ρ.K ⟨τ, c⟩) ≤ 0 := by
    have hf : ρ.M.rel (ρ.high a) (ρ.K ⟨t₀, c⟩) ≠ ⊤ := by rw [ht]; exact ENNReal.coe_ne_top
    rw [← ENNReal.add_le_add_iff_left hf, add_zero, ← h1, e, ht]
    exact_mod_cast h (fun _ : Unit => ⟨t₀, c⟩) a (fun _ _ => 1) c
  exact (inf_comm _ _).trans_le (ρ.M.strict (le_zero_iff.1 h0))

section cut
variable (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ)

private theorem glb_approximable_by_finset : ∃ G, IsGLB {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} G ∧
    ∀ ε > (0 : ℝ≥0∞), ∃ t : Finset (ρ.Sub Unit),
      (t : Set _) ⊆ {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} ∧
        ρ.M.rel (t.inf id) G ≤ ε :=
  glb_approximation_by_finite_infima ρ.M _ (ρ.K k₀) (ρ.U ⟨γ 0, c - 0 * b⟩ ⊔ ρ.K k₀) ⟨0, le_rfl, rfl⟩
    (by rintro _ ⟨y, -, rfl⟩; exact le_sup_right)
    (by rw [ρ.M.rel_sup_right_eq_submodule_relation_properties, rel_U_K_eq_n]; exact ENNReal.coe_ne_top)

theorem glb_characterization_of :
    IsGLB {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} (ρ.step_indicator_diff_orthogonal_pair_lattice_steps k₀ γ c b) := by
  have h := (glb_approximable_by_finset ρ k₀ γ c b).imp fun _ h => h.1
  rw [relation_data_indexed_norm_entropy_fiber.step_indicator_diff_orthogonal_pair_lattice_steps, dite_eq_left h]
  exact h.choose_spec

theorem le_each_member {y : ℝ} (hy : 0 ≤ y) : ρ.step_indicator_diff_orthogonal_pair_lattice_steps k₀ γ c b ≤ ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀ :=
  (glb_characterization_of ρ k₀ γ c b).1 ⟨y, hy, rfl⟩

theorem rho_K_lower_bound {A : ρ.Sub Unit} (h : ∀ y ≥ (0 : ℝ), A ≤ ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) :
    A ≤ ρ.step_indicator_diff_orthogonal_pair_lattice_steps k₀ γ c b :=
  (glb_characterization_of ρ k₀ γ c b).2 <| by rintro _ ⟨y, hy, rfl⟩; exact h y hy

theorem approximation_of_by_finite_inf {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ Y : Finset ℝ, (∀ y ∈ Y, 0 ≤ y) ∧
    ρ.M.rel (Y.inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.step_indicator_diff_orthogonal_pair_lattice_steps k₀ γ c b) ≤ ε := by
  obtain ⟨G, hG, ht⟩ := glb_approximable_by_finset ρ k₀ γ c b
  obtain ⟨t, height_one_spectrum_of_maximal, hle⟩ := ht ε hε
  rw [hG.unique (glb_characterization_of ρ k₀ γ c b)] at hle
  simp only [Set.subset_def, mem_coe, Set.mem_ofPred_eq] at height_one_spectrum_of_maximal
  choose! f rational_in_zmultiples_implies_zero hf using height_one_spectrum_of_maximal
  refine ⟨t.image f, by simpa using rational_in_zmultiples_implies_zero,
    (ρ.M.rel_monotone_left (Finset.le_inf fun A hA => ?_) _).trans hle⟩
  rw [id, hf A hA]
  exact Finset.inf_le (mem_image_of_mem f hA)

theorem monotonicity_of_fiber_count_bounds {c c' b b' : ℝ} (hc : c ≤ c') (hb : b' ≤ b) :
    ρ.step_indicator_diff_orthogonal_pair_lattice_steps k₀ γ c b ≤ ρ.step_indicator_diff_orthogonal_pair_lattice_steps k₀ γ c' b' :=
  rho_K_lower_bound ρ k₀ γ c' b' fun y hy => (le_each_member ρ k₀ γ c b hy).trans <|
    sup_le_sup_right (ρ.monotone_map_x (show (⟨γ y, c - y * b⟩ : Tag C) ≤ ⟨γ y, c' - y * b'⟩ from
      ⟨rfl, by nlinarith⟩)) _

theorem rel_U_shift_exp_formula (h : r.rmk_exp_scaling) (x : Tag C) {δ : ℝ} (hδ : 0 ≤ δ) :
    ρ.M.rel (ρ.U (x.up δ) ⊔ ρ.K k₀) (ρ.U x ⊔ ρ.K k₀) =
      ENNReal.ofReal ((Real.exp δ - 1) * r.stab_one k₀ x) := by
  have hx : ρ.U x ≤ ρ.U (x.up δ) := ρ.monotone_map_x ⟨rfl, le_add_of_nonneg_right hδ⟩
  have hn : (r.N (fun _ : Unit => k₀) (fun _ => x.up δ) 1 : ℝ) = Real.exp δ * r.stab_one k₀ x :=
    h.col _ (fun _ => x) 1 δ
  have e := ρ.M.rel_add (A := ρ.U (x.up δ) ⊔ ρ.K k₀) le_sup_right (sup_le_sup_right hx _)
  rw [ρ.M.rel_sup_right_eq_submodule_relation_properties, ρ.M.rel_sup_right_eq_submodule_relation_properties, rel_U_K_eq_n, rel_U_K_eq_n] at e
  rw [ENNReal.eq_sub_of_add_eq ENNReal.coe_ne_top e.symm, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_sub _ (NNReal.coe_nonneg _), hn, matrix_norm_structure_indexed_norm_entropy_fiber.stab_one]
  ring_nf

theorem glb_of_strictly_smaller_b (h : r.rmk_exp_scaling) :
    IsGLB {A | ∃ b' < b, A = ρ.step_indicator_diff_orthogonal_pair_lattice_steps k₀ γ c b'} (ρ.step_indicator_diff_orthogonal_pair_lattice_steps k₀ γ c b) := by
  refine ⟨by rintro _ ⟨b', hb', rfl⟩; exact monotonicity_of_fiber_count_bounds ρ k₀ γ le_rfl hb'.le,
    fun G hG => rho_K_lower_bound ρ k₀ γ c b fun y hy => ρ.M.strict (le_zero_iff.1 ?_)⟩
  have ht : Tendsto (fun η : ℝ =>
      ENNReal.ofReal ((Real.exp (y * η) - 1) * r.stab_one k₀ ⟨γ y, c - y * b⟩)) (𝓝[>] 0) (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal (tendsto_nhdsWithin_of_tendsto_nhds ?_)
    simpa using ((by fun_prop : Continuous fun η : ℝ =>
      (Real.exp (y * η) - 1) * r.stab_one k₀ ⟨γ y, c - y * b⟩)).tendsto 0
  refine ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun η (hη : 0 < η) => ?_)
  rw [← rel_U_shift_exp_formula ρ k₀ h _ (mul_nonneg hy hη.le)]
  have e : (⟨γ y, c - y * (b - η)⟩ : Tag C) = Tag.up (y * η) ⟨γ y, c - y * b⟩ :=
    Tag.ext rfl (by simp only [Tag.up]; ring)
  exact ρ.M.rel_monotone_left (e ▸ (hG ⟨b - η, by linarith, rfl⟩).trans (le_each_member ρ k₀ γ c _ hy)) _

variable (ρ' : relation_data_indexed_norm_entropy_fiber r')

theorem U_K_pair (x : Tag C) :
    submodule_correspondence ρ ρ' (fun _ : Unit => k₀) Unit (ρ.U x ⊔ ρ.K k₀) (ρ'.U x ⊔ ρ'.K k₀) := by
  simpa [sup_of_unit_matrix, kernel_empty_index_eq_top, sub_pow_unit_eq_id, low_of_unit_eq_K] using submodule_correspondence.basic (ρ := ρ) (ρ' := ρ')
    (b₀ := fun _ : Unit => k₀) (fun _ : Unit => x) (Empty.elim : Empty → Tag R)
    (Matrix.of fun (_ : Unit) (_ : Unit) => (1 : ℚ)) 0 (1 : Matrix Unit Unit ℚ)

theorem finset_inf_U_K {Y : Finset ℝ} (hY : Y.Nonempty) (x : ℝ → Tag C) :
    submodule_correspondence ρ ρ' (fun _ : Unit => k₀) Unit
    (Y.inf fun y => ρ.U (x y) ⊔ ρ.K k₀) (Y.inf fun y => ρ'.U (x y) ⊔ ρ'.K k₀) := by
  induction hY using Finset.Nonempty.cons_induction with
  | singleton a => simpa using U_K_pair ρ k₀ ρ' (x a)
  | cons a s _ _ ih => simpa using (U_K_pair ρ k₀ ρ' (x a)).inf ih

private theorem symmetric_approximation_tendsto {ε : ℕ → ℝ≥0∞} (hε : Tendsto ε atTop (𝓝 0)) {Y Z : ℕ → Finset ℝ}
    (hY : ∀ n, ρ.M.rel ((Y n).inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.step_indicator_diff_orthogonal_pair_lattice_steps k₀ γ c b) ≤ ε n)
    (map_eq_target : ∀ n, Y n ⊆ Z n) (one_point_weighted_sum_probabilistic_independence_bounds : ∀ n, ∀ y ∈ Z n, 0 ≤ y) :
    Tendsto (fun n => ρ.M.rel ((Z n).inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.step_indicator_diff_orthogonal_pair_lattice_steps k₀ γ c b) +
      ρ.M.rel (ρ.step_indicator_diff_orthogonal_pair_lattice_steps k₀ γ c b) ((Z n).inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε (fun _ => zero_le)
    fun n => ?_
  rw [ρ.M.rel_zero_of_le (Finset.le_inf fun y hy => le_each_member ρ k₀ γ c b (one_point_weighted_sum_probabilistic_independence_bounds n y hy)), add_zero]
  exact (ρ.M.rel_monotone_left (Finset.inf_mono (map_eq_target n)) _).trans (hY n)

theorem compatibility_of_under_morphism : submodule_correspondence ρ ρ' (fun _ : Unit => k₀) Unit (ρ.step_indicator_diff_orthogonal_pair_lattice_steps k₀ γ c b) (ρ'.step_indicator_diff_orthogonal_pair_lattice_steps k₀ γ c b) := by
  have hn (n : ℕ) : 0 < ((n : ℝ≥0∞))⁻¹ := ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n)
  choose Y log_height_nonneg hY using fun n => approximation_of_by_finite_inf ρ k₀ γ c b (hn n)
  choose Y' h_base_eq hY' using fun n => approximation_of_by_finite_inf ρ' k₀ γ c b (hn n)
  have one_point_weighted_sum_probabilistic_independence_bounds (n : ℕ) : ∀ y ∈ insert 0 (Y n ∪ Y' n), 0 ≤ y := by
    simp only [mem_insert, mem_union]
    rintro y (rfl | hy | hy); exacts [le_rfl, log_height_nonneg n y hy, h_base_eq n y hy]
  exact submodule_correspondence.lim (fun n => finset_inf_U_K ρ k₀ ρ' (insert_nonempty 0 (Y n ∪ Y' n)) _)
    (symmetric_approximation_tendsto ρ k₀ γ c b ENNReal.tendsto_inv_nat_nhds_zero hY
      (fun _ => subset_union_left.trans (subset_insert _ _)) one_point_weighted_sum_probabilistic_independence_bounds)
    (symmetric_approximation_tendsto ρ' k₀ γ c b ENNReal.tendsto_inv_nat_nhds_zero hY'
      (fun _ => subset_union_right.trans (subset_insert _ _)) one_point_weighted_sum_probabilistic_independence_bounds)
end cut

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.submodule_lattice_relation
