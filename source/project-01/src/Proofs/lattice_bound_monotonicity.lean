module

public import Proofs.subspace_relation_distributivity
public import Proofs.approximate_glb_lattice

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.submodule_lattice_relation
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub relation_data_indexed_norm_entropy_fiber
variable {C R : Type} {r r' : finite_gen_and_algebraic_trivial C R} (ρ : relation_data_indexed_norm_entropy_fiber r) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem tag_upper_bound_by_high (a : ι → Tag C) (i : ι) : ρ.U (a i) ≤ ρ.high a := le_sup (f := ρ.U ∘ a) (mem_univ i)
theorem low_le_K (b : κ → Tag R) (k : κ) : ρ.low b ≤ ρ.K (b k) := inf_le (f := ρ.K ∘ b) (mem_univ k)

theorem high_option_elim_eq_sup_submodule_lattice_relation_2 (x : Tag C) (a : ι → Tag C) : ρ.high (fun o : Option ι => o.elim x a) = ρ.U x ⊔ ρ.high a := by
  refine le_antisymm (Finset.sup_le ?_) (sup_le (tag_upper_bound_by_high ρ (fun o : Option ι => o.elim x a) none)
    (Finset.sup_le fun i _ => tag_upper_bound_by_high ρ (fun o : Option ι => o.elim x a) (some i)))
  rintro (_ | i) -
  exacts [le_sup_left, le_sup_of_le_right (tag_upper_bound_by_high ρ a i)]

theorem low_option_elim_eq_inf_submodule_lattice_relation_2 (x : Tag R) (b : κ → Tag R) : ρ.low (fun o : Option κ => o.elim x b) = ρ.K x ⊓ ρ.low b := by
  refine le_antisymm (le_inf (low_le_K ρ (fun o : Option κ => o.elim x b) none)
    (Finset.le_inf fun k _ => low_le_K ρ (fun o : Option κ => o.elim x b) (some k))) (Finset.le_inf ?_)
  rintro (_ | k) -
  exacts [inf_le_left, inf_le_of_right_le (low_le_K ρ b k)]

theorem high_const_unit_eq_U (x : Tag C) : ρ.high (fun _ : Unit => x) = ρ.U x := by simp [high]
theorem low_eq_K (x : Tag R) : ρ.low (fun _ : Unit => x) = ρ.K x := by simp [low]

theorem U_monotone_in_u {u u₀ : C} (h : r.rmk_monotone_in_element u u₀) (c : ℝ) (b : κ → Tag R) :
    ρ.U ⟨u, c⟩ ≤ ρ.U ⟨u₀, c⟩ ⊔ ρ.low b := by
  have le := ENNReal.coe_le_coe.2 (h b (fun _ : Unit => ⟨u₀, c⟩) (fun _ _ => 1) c)
  rw [← rel_high_low_eq ρ, ← rel_high_low_eq ρ, high_option_elim_eq_sup_submodule_lattice_relation_2, high_option_elim_eq_sup_submodule_lattice_relation_2, high_const_unit_eq_U, sup_idem] at le
  have fin : ρ.M.rel (ρ.U ⟨u₀, c⟩) (ρ.low b) ≠ ∞ := by
    rw [← high_const_unit_eq_U, rel_high_low_eq]; exact ENNReal.coe_ne_top
  rw [← ρ.M.rel_sup_right, sup_assoc, ρ.M.rel_add (le_sup_right : _ ≤ ρ.U ⟨u₀, c⟩ ⊔ ρ.low b) le_sup_right,
    ρ.M.rel_sup_right, ρ.M.rel_sup_right] at le
  exact ρ.M.strict (le_zero_iff.1 ((ENNReal.add_le_add_iff_right fin).1 (le.trans_eq (zero_add _).symm)))

theorem K_monotone_in_t {τ t₀ : R} (h : r.monotone_in_tau τ t₀) (c : ℝ) (a : ι → Tag C) :
    ρ.K ⟨t₀, c⟩ ⊓ ρ.high a ≤ ρ.K ⟨τ, c⟩ := by
  have le := ENNReal.coe_le_coe.2 (h (fun _ : Unit => ⟨t₀, c⟩) a (fun _ _ => 1) c)
  rw [← rel_high_low_eq ρ, ← rel_high_low_eq ρ, low_option_elim_eq_inf_submodule_lattice_relation_2, low_option_elim_eq_inf_submodule_lattice_relation_2, low_eq_K, inf_idem] at le
  have fin : ρ.M.rel (ρ.high a) (ρ.K ⟨t₀, c⟩) ≠ ∞ := by
    rw [← low_eq_K, rel_high_low_eq]; exact ENNReal.coe_ne_top
  rw [inf_comm, rel_meet_distributivity, inf_comm] at le
  exact ρ.M.strict (le_zero_iff.1 ((ENNReal.add_le_add_iff_left fin).1 (le.trans_eq (add_zero _).symm)))

section cut
variable (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ)

theorem rel_U_sup_K_ne_infty (x : Tag C) : ρ.M.rel (ρ.U x ⊔ ρ.K k₀) (ρ.K k₀) ≠ ∞ := by
  rw [ρ.M.rel_sup_right, rel_U_K_eq]; exact ENNReal.coe_ne_top

private theorem existence_delta_D_K : ∃ G, IsGLB {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} G ∧
    ∀ ε > (0 : ℝ≥0∞), ∃ t : Finset (ρ.Sub Unit),
      (t : Set _) ⊆ {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} ∧ ρ.M.rel (t.inf id) G ≤ ε :=
  approximate_glb_for_subobjects ρ.M _ (ρ.K k₀) _ ⟨0, le_rfl, rfl⟩ (fun _ ⟨_, _, e⟩ => e ▸ le_sup_right) (rel_U_sup_K_ne_infty ρ k₀ _)

theorem is_glb_fiber_count_bounds : IsGLB {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} (ρ.step_indicator_diff_orthogonal_pair_lattice_steps k₀ γ c b) := by
  have h := (existence_delta_D_K ρ k₀ γ c b).imp fun _ => And.left
  rw [step_indicator_diff_orthogonal_pair_lattice_steps, dite_eq_left h]
  exact h.choose_spec

theorem le_each_member {y : ℝ} (hy : 0 ≤ y) : ρ.step_indicator_diff_orthogonal_pair_lattice_steps k₀ γ c b ≤ ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀ :=
  (is_glb_fiber_count_bounds ρ k₀ γ c b).1 ⟨y, hy, rfl⟩

theorem k_bound_le {A : ρ.Sub Unit} (h : ∀ y ≥ (0 : ℝ), A ≤ ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) : A ≤ ρ.step_indicator_diff_orthogonal_pair_lattice_steps k₀ γ c b :=
  (is_glb_fiber_count_bounds ρ k₀ γ c b).2 fun _ ⟨y, hy, e⟩ => e ▸ h y hy

theorem finite_approximation_fiber_count_bounds {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ Y : Finset ℝ, (∀ y ∈ Y, 0 ≤ y) ∧
    ρ.M.rel (Y.inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.step_indicator_diff_orthogonal_pair_lattice_steps k₀ γ c b) ≤ ε := by
  obtain ⟨G, hG, of_target⟩ := existence_delta_D_K ρ k₀ γ c b
  obtain ⟨t, ht, le⟩ := of_target ε hε
  choose! y hy e using ht
  refine ⟨t.image y, fun _ h => ?_, ?_⟩
  · obtain ⟨A, hA, rfl⟩ := mem_image.1 h
    exact hy hA
  · rw [(is_glb_fiber_count_bounds ρ k₀ γ c b).unique hG]
    exact (ρ.M.rel_mono_left_modular_lattice_metric_2 (Finset.le_inf fun A hA => (inf_le (mem_image_of_mem y hA)).trans (e hA).ge) G).trans le

theorem monotone_fiber_count_bounds {c c' b b' : ℝ} (hc : c ≤ c') (hb : b' ≤ b) : ρ.step_indicator_diff_orthogonal_pair_lattice_steps k₀ γ c b ≤ ρ.step_indicator_diff_orthogonal_pair_lattice_steps k₀ γ c' b' :=
  k_bound_le ρ k₀ γ c' b' fun y hy => (le_each_member ρ k₀ γ c b hy).trans <| sup_le_sup_right
    (ρ.monotone_map_x (show (⟨γ y, c - y * b⟩ : Tag C) ≤ ⟨γ y, c' - y * b'⟩ from
      ⟨rfl, sub_le_sub hc (mul_le_mul_of_nonneg_left hb hy)⟩)) _

theorem rel_up_delta_formula (h : r.good_shift_structure) (x : Tag C) {δ : ℝ} (hδ : 0 ≤ δ) :
    ρ.M.rel (ρ.U (x.up δ) ⊔ ρ.K k₀) (ρ.U x ⊔ ρ.K k₀) = ENNReal.ofReal ((Real.exp δ - 1) * r.one_2 k₀ x) := by
  have le : ρ.U x ≤ ρ.U (x.up δ) := ρ.monotone_map_x ⟨rfl, le_add_of_nonneg_right hδ⟩
  have add := ρ.M.rel_add (le_sup_right : ρ.K k₀ ≤ ρ.U x ⊔ ρ.K k₀) (sup_le_sup_right le _)
  rw [ρ.M.rel_sup_right, ρ.M.rel_sup_right, rel_U_K_eq, rel_U_K_eq] at add
  have shift : (r.N (fun _ : Unit => k₀) (fun _ : Unit => x.up δ) 1 : ℝ) = Real.exp δ * r.one_2 k₀ x :=
    h.col (fun _ : Unit => k₀) (fun _ : Unit => x) 1 δ
  rw [ENNReal.eq_sub_of_add_eq ENNReal.coe_ne_top add.symm, sub_mul, one_mul, ← shift, norm_structure_indexed_norm_entropy_fiber.one_2,
    ENNReal.ofReal_sub _ (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]

theorem glb_limit_from_below (h : r.good_shift_structure) : IsGLB {A | ∃ b' < b, A = ρ.step_indicator_diff_orthogonal_pair_lattice_steps k₀ γ c b'} (ρ.step_indicator_diff_orthogonal_pair_lattice_steps k₀ γ c b) := by
  refine ⟨fun _ ⟨b', hb, e⟩ => e ▸ monotone_fiber_count_bounds ρ k₀ γ le_rfl hb.le, fun G hG => k_bound_le ρ k₀ γ c b fun y hy => ?_⟩
  let x : Tag C := ⟨γ y, c - y * b⟩
  have lim : Tendsto (fun η : ℝ => ENNReal.ofReal ((Real.exp (y * η) - 1) * r.one_2 k₀ x)) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun η : ℝ => ENNReal.ofReal ((Real.exp (y * η) - 1) * r.one_2 k₀ x) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ρ.M.strict (le_zero_iff.1 (ge_of_tendsto lim (eventually_nhdsWithin_of_forall fun η hη => ?_)))
  have hη : 0 < η := hη
  rw [← rel_up_delta_formula ρ k₀ h x (mul_nonneg hy hη.le)]
  refine ρ.M.rel_mono_left_modular_lattice_metric_2 ((hG ⟨b - η, sub_lt_self b hη, rfl⟩).trans ((le_each_member ρ k₀ γ c _ hy).trans_eq ?_)) _
  rw [show x.up (y * η) = ⟨γ y, c - y * (b - η)⟩ from Tag.ext rfl (by simp only [Tag.up, x]; ring)]

variable (ρ' : relation_data_indexed_norm_entropy_fiber r')

theorem rel_single_tag_eq (x : Tag C) :
    relation_structure ρ ρ' (fun _ : Unit => k₀) Unit (ρ.U x ⊔ ρ.K k₀) (ρ'.U x ⊔ ρ'.K k₀) := by
  have h := relation_structure.basic (ρ := ρ) (ρ' := ρ') (b₀ := fun _ : Unit => k₀) (fun _ : Unit => x) (Empty.elim : Empty → _)
    (Matrix.of fun (_ : Unit) _ => 1) 0 (1 : Matrix Unit Unit ℚ)
  simpa [image_of_one_eq_sup, kernel_empty_eq_top, sub_pow_unit_eq_id, low_eq_K] using h

theorem rel_finset_inf_eq {Y : Finset ℝ} (hY : Y.Nonempty) (x : ℝ → Tag C) : relation_structure ρ ρ' (fun _ : Unit => k₀) Unit
    (Y.inf fun y => ρ.U (x y) ⊔ ρ.K k₀) (Y.inf fun y => ρ'.U (x y) ⊔ ρ'.K k₀) := by
  induction hY using Finset.Nonempty.cons_induction with
  | singleton y => simpa only [inf_singleton] using rel_single_tag_eq ρ k₀ ρ' (x y)
  | cons y Y hy _ ih => simpa only [inf_cons] using (rel_single_tag_eq ρ k₀ ρ' (x y)).inf ih

private theorem rel_approx_tendsto_zero {ε : ℕ → ℝ≥0∞} (hε : Tendsto ε atTop (𝓝 0)) {Y Z : ℕ → Finset ℝ}
    (hY : ∀ n, ρ.M.rel ((Y n).inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.step_indicator_diff_orthogonal_pair_lattice_steps k₀ γ c b) ≤ ε n)
    (map_eq_target : ∀ n, Y n ⊆ Z n) (morphism_evaluation_at_points : ∀ n, ∀ y ∈ Z n, 0 ≤ y) :
    Tendsto (fun n => ρ.M.rel ((Z n).inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.step_indicator_diff_orthogonal_pair_lattice_steps k₀ γ c b) +
      ρ.M.rel (ρ.step_indicator_diff_orthogonal_pair_lattice_steps k₀ γ c b) ((Z n).inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε (fun _ => zero_le) fun n => ?_
  rw [ρ.M.rel_eq_zero_of_le_modular_lattice_metric (Finset.le_inf fun y hy => le_each_member ρ k₀ γ c b (morphism_evaluation_at_points n y hy)), add_zero]
  exact (ρ.M.rel_mono_left_modular_lattice_metric_2 (inf_mono (map_eq_target n)) _).trans (hY n)

theorem rel_eq_2 : relation_structure ρ ρ' (fun _ : Unit => k₀) Unit (ρ.step_indicator_diff_orthogonal_pair_lattice_steps k₀ γ c b) (ρ'.step_indicator_diff_orthogonal_pair_lattice_steps k₀ γ c b) := by
  have pos : ∀ n : ℕ, (0 : ℝ≥0∞) < (n : ℝ≥0∞)⁻¹ := fun n => ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n)
  choose Y hY of_target using fun n => finite_approximation_fiber_count_bounds ρ k₀ γ c b (pos n)
  choose Y' hY' valuation_inequality_via_constant_substitution using fun n => finite_approximation_fiber_count_bounds ρ' k₀ γ c b (pos n)
  have morphism_evaluation_at_points : ∀ n, ∀ y ∈ insert 0 (Y n ∪ Y' n), (0 : ℝ) ≤ y := fun n y hy => by
    rcases mem_insert.1 hy with rfl | hy
    exacts [le_rfl, (mem_union.1 hy).elim (hY n y) (hY' n y)]
  exact .lim (fun n => rel_finset_inf_eq ρ k₀ ρ' (insert_nonempty 0 (Y n ∪ Y' n)) fun y => ⟨γ y, c - y * b⟩)
    (rel_approx_tendsto_zero ρ k₀ γ c b ENNReal.tendsto_inv_nat_nhds_zero of_target
      (fun _ => subset_union_left.trans (subset_insert _ _)) morphism_evaluation_at_points)
    (rel_approx_tendsto_zero ρ' k₀ γ c b ENNReal.tendsto_inv_nat_nhds_zero valuation_inequality_via_constant_substitution
      (fun _ => subset_union_right.trans (subset_insert _ _)) morphism_evaluation_at_points)
end cut

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.submodule_lattice_relation
