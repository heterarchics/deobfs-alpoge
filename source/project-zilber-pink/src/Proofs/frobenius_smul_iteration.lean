module
public import Proofs.bilinear_form_smul
public import Proofs.complete_lattice_valuation_rank
public import Proofs.metric_lattice_lift

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub
namespace matrix_step_filtration_foundations.monotone_retraction_generator
variable {K : Type} [Field K] {Λ : chain_threshold_structure K} {M : finite_strict_complete_distance.{0} K}

theorem smul_z_component_mul_compat (c : pair_with_step_bound M) (a b : ℕ) : ((c.smul a).smul b).z = (c.smul (b * a)).z := by
  rw [smul_z_component, smul_z_component, smul_z_component, smul_smul, Nat.cast_mul]
theorem smul_zprime_component_mul_compat (c : pair_with_step_bound M) (a b : ℕ) : ((c.smul a).smul b).z' = (c.smul (b * a)).z' := by
  rw [smul_z_prime_component, smul_z_prime_component, smul_z_prime_component, smul_smul, Nat.cast_mul]

def gen_sub_def (Λ : chain_threshold_structure K) (f : ℕ) (s : OnePoint K) (c : pair_with_step_bound M) (𝔟 : integral_element_structure M) : M.Sub Unit :=
  𝔟.proj_map_x (one_point_matrix_matrix_step_filtration_foundations (Λ.factorization_exponent_stability_result f s)) c

theorem gen_sub_well_defined {f : ℕ} {s : OnePoint K} {c c' : pair_with_step_bound M} (𝔟 : integral_element_structure M) (hz : c'.z = c.z) (hz' : c'.z' = c.z') :
    gen_sub_def Λ f s c' 𝔟 = gen_sub_def Λ f s c 𝔟 := bilinear_congr_z (det_nonzero_one_point _) 𝔟 hz hz'

theorem iterate_smul_q_zero (f : ℕ) (s : OnePoint K) (c : pair_with_step_bound M) (𝔟 : integral_element_structure M) :
    gen_sub_def Λ f s (c.smul (Λ.q ^ 0)) 𝔟 = gen_sub_def Λ f s c 𝔟 := gen_sub_well_defined 𝔟 (by simp [smul_z_component]) (by simp [smul_z_prime_component])

theorem iterate_succ_smul_q_pull (f : ℕ) (s : OnePoint K) (c : pair_with_step_bound M) (𝔟 : integral_element_structure M) :
    gen_sub_def Λ (f + 1) s (c.smul Λ.q) (𝔟.pull Λ) = gen_sub_def Λ f s c 𝔟 := by
  unfold gen_sub_def
  rw [integral_element_structure.pull_smul_identity, chain_threshold_structure.up_one_down_succ_eq_down]

private theorem iterate_val_eq_basis_val (f : ℕ) (s : OnePoint K) (c : pair_with_step_bound M) (𝔟 : integral_element_structure M) : val (gen_sub_def Λ f s c 𝔟) = 𝔟.rank_in_subset :=
  (finite_strict_complete_distance.val_unfold _).trans (integral_element_structure.swap_image_rank_one (det_nonzero_one_point _) 𝔟 c)

variable [Infinite K]

private theorem iterate_rel_monotone (f : ℕ) (s : OnePoint K) (c : pair_with_step_bound M) {𝔟 approx_extension : integral_element_structure M} (h : 𝔟.bdd_above_condition) (h' : approx_extension.bdd_above_condition) :
    valued_lattice.rel (gen_sub_def Λ f s c 𝔟) (gen_sub_def Λ f s c approx_extension) ≤ valued_lattice.rel (transfer_structure_embedding_tower_proportionality.gen Λ f 𝔟 h) (transfer_structure_embedding_tower_proportionality.gen Λ f approx_extension h') := by
  have boolean_component_weight := valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 (le_inf (integral_element_structure.monotone_in_basis c (integral_element_structure.le_iff_forall_b_le.2 fun _ => inf_le_left))
    (integral_element_structure.monotone_in_basis c (integral_element_structure.le_iff_forall_b_le.2 fun _ => inf_le_right)) :
    gen_sub_def Λ f s c (𝔟.good_map_inter approx_extension) ≤ gen_sub_def Λ f s c 𝔟 ⊓ gen_sub_def Λ f s c approx_extension)
  rw [iterate_val_eq_basis_val] at boolean_component_weight
  rw [valued_lattice.rel, valued_lattice.rel, ← transfer_structure_embedding_tower_proportionality.gen_preserves_meet, transfer_structure_embedding_tower_proportionality.gen_val_equals_val, transfer_structure_embedding_tower_proportionality.gen_val_equals_val, iterate_val_eq_basis_val]
  linarith

theorem zmod_lift_decomposition (f k : ℕ) (𝔟 : integral_element_structure M) (h : 𝔟.bdd_above_condition) : ∃ approx_extension h', transfer_structure_embedding_tower_proportionality.gen Λ (f + k) approx_extension h' = transfer_structure_embedding_tower_proportionality.gen Λ f 𝔟 h ∧
    ∀ s c, gen_sub_def Λ (f + k) s (c.smul (Λ.q ^ k)) approx_extension = gen_sub_def Λ f s c 𝔟 := by
  induction k with
  | zero => exact ⟨𝔟, h, rfl, fun s c => iterate_smul_q_zero f s c 𝔟⟩
  | succ k ih =>
    obtain ⟨approx_extension, h', hg, ht⟩ := ih
    refine ⟨approx_extension.pull Λ, (approx_extension.pull_scales_by_q Λ).2.1.2 h', (transfer_structure_embedding_tower_proportionality.gen_succ_pull_eq_gen_complete_lattice_valuation_rank_3 (f + k) h').trans hg, fun s c => ?_⟩
    refine ((gen_sub_well_defined _ ?_ ?_).trans (iterate_succ_smul_q_pull (f + k) s (c.smul (Λ.q ^ k)) approx_extension)).trans (ht s c) <;>
      simp only [smul_z_component_mul_compat, smul_zprime_component_mul_compat, pow_succ']

private theorem iterate_extend_substep (j : ℕ) (s : OnePoint K) (c : pair_with_step_bound M) {i m : ℕ} (hm : i ≤ m) (𝔟 : integral_element_structure M) (h : 𝔟.bdd_above_condition) :
    ∃ 𝔞 ha, transfer_structure_embedding_tower_proportionality.gen Λ (j + m) 𝔞 ha = transfer_structure_embedding_tower_proportionality.gen Λ (j + i) 𝔟 h ∧
      gen_sub_def Λ (j + m) s (c.smul (Λ.q ^ m)) 𝔞 = gen_sub_def Λ (j + i) s (c.smul (Λ.q ^ i)) 𝔟 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨𝔞, ha, hg, ht⟩ := zmod_lift_decomposition (Λ := Λ) (j + i) k 𝔟 h
  refine ⟨𝔞, ha, by rw [← Nat.add_assoc]; exact hg, ?_⟩
  rw [← ht s (c.smul (Λ.q ^ i)), ← Nat.add_assoc]
  exact gen_sub_well_defined _ (by rw [smul_z_component_mul_compat, ← pow_add, Nat.add_comm k i])
    (by rw [smul_zprime_component_mul_compat, ← pow_add, Nat.add_comm k i])

def gen_set_at_j (Λ : chain_threshold_structure K) (M : finite_strict_complete_distance.{0} K) (j : ℕ) : Set (transfer_structure_embedding_tower_proportionality Λ M) := {x | ∃ i 𝔟 h, x = transfer_structure_embedding_tower_proportionality.gen Λ (j + i) 𝔟 h}

theorem element_belongs_to_epsilon_level_set (j : ℕ) (x : transfer_structure_embedding_tower_proportionality Λ M) : x ∈ valued_lattice.definable_x (gen_set_at_j Λ M j) := fun ε hε => by
  obtain ⟨f, 𝔟, h, hn⟩ := x.2 (ε / 2) (half_pos hε)
  obtain ⟨approx_extension, h', he, -⟩ := zmod_lift_decomposition (Λ := Λ) f j 𝔟 h
  have Z_satisfies_relation : valued_lattice.D1_lt_d x (transfer_structure_embedding_tower_proportionality.gen Λ f 𝔟 h) ≤ ε / 2 := (transfer_structure_embedding_tower_proportionality.sup_dist_char_pointwise _ _ _).2 hn
  refine ⟨_, ⟨f, approx_extension, h', rfl⟩, ?_⟩
  rw [Nat.add_comm, he]
  linarith

structure monotone_retraction_structure (j : ℕ) (s : OnePoint K) (c : pair_with_step_bound M) (F : transfer_structure_embedding_tower_proportionality Λ M →o M.Sub Unit) : Prop where
  val : ∀ x, val (F x) = val x
  gen : ∀ i 𝔟 h, F (transfer_structure_embedding_tower_proportionality.gen Λ (j + i) 𝔟 h) = gen_sub_def Λ (j + i) s (c.smul (Λ.q ^ i)) 𝔟

theorem exists_monotone_map (j : ℕ) (s : OnePoint K) (c : pair_with_step_bound M) : ∃ F : transfer_structure_embedding_tower_proportionality Λ M →o M.Sub Unit, monotone_retraction_structure j s c F := by
  let P : transfer_structure_embedding_tower_proportionality Λ M → M.Sub Unit → Prop := fun x S =>
    ∃ i 𝔟 h, x = transfer_structure_embedding_tower_proportionality.gen Λ (j + i) 𝔟 h ∧ S = gen_sub_def Λ (j + i) s (c.smul (Λ.q ^ i)) 𝔟
  have short : ∀ {a a' b b'}, P a a' → P b b' → valued_lattice.rel a' b' ≤ valued_lattice.rel a b := by
    rintro _ _ _ _ ⟨i, 𝔟, h, rfl, rfl⟩ ⟨i', approx_extension, h', rfl, rfl⟩
    obtain ⟨𝔞, ha, ga, ta⟩ := iterate_extend_substep (Λ := Λ) j s c (le_max_left i i') 𝔟 h
    obtain ⟨h_approx_extension, ha', a_i_in_sphere_radius_one, chain_tails_property⟩ := iterate_extend_substep (Λ := Λ) j s c (le_max_right i i') approx_extension h'
    rw [← ga, ← a_i_in_sphere_radius_one, ← ta, ← chain_tails_property]
    exact iterate_rel_monotone _ _ _ ha ha'
  have dense : ∀ a, a ∈ valued_lattice.definable_x {b | ∃ b', P b b'} := fun a ε hε => by
    obtain ⟨b, ⟨i, 𝔟, h, rfl⟩, hb⟩ := element_belongs_to_epsilon_level_set j a ε hε
    exact ⟨_, ⟨_, i, 𝔟, h, rfl, rfl⟩, hb⟩
  have val_eq : ∀ {a a'}, P a a' → val a' = val a := by
    rintro _ _ ⟨i, 𝔟, h, rfl, rfl⟩
    rw [iterate_val_eq_basis_val, transfer_structure_embedding_tower_proportionality.gen_val_equals_val]
  obtain ⟨F, hP, boolean_component_weight⟩ := valued_lattice.order_preserving_lift_existence short dense val_eq
  exact ⟨F, ⟨boolean_component_weight, fun i 𝔟 h => hP _ _ ⟨i, 𝔟, h, rfl, rfl⟩⟩⟩

theorem monotone_map_uniqueness (j : ℕ) {L : Type*} [valued_complete_lattice L] {F G : transfer_structure_embedding_tower_proportionality Λ M → L} (hF : Monotone F) (hG : Monotone G)
    (fiber_measure_def : ∀ x, val (F x) = val x) (eval_all_zero : ∀ x, val (G x) = val x)
    (h : ∀ i 𝔟 h, F (transfer_structure_embedding_tower_proportionality.gen Λ (j + i) 𝔟 h) = G (transfer_structure_embedding_tower_proportionality.gen Λ (j + i) 𝔟 h)) (x : transfer_structure_embedding_tower_proportionality Λ M) : F x = G x := by
  refine valued_lattice.lipschitz_extension_to_linear (element_belongs_to_epsilon_level_set j) (f := F) (g := G)
    (valued_lattice.monotone_lipschitz_distance_bound hF fun a b _ => by rw [fiber_measure_def, fiber_measure_def])
    (valued_lattice.monotone_lipschitz_distance_bound hG fun a b _ => by rw [eval_all_zero, eval_all_zero]) ?_ x
  rintro _ ⟨i, 𝔟, h', rfl⟩
  exact h i 𝔟 h'

theorem eq_gen_const (f : ℕ) (S : M.Sub Unit) : transfer_structure_embedding_tower_proportionality.ring_hom_agreement_on_vanishing_elements Λ S = transfer_structure_embedding_tower_proportionality.gen Λ f (integral_element_structure.const S) (integral_element_structure.const_satisfies_with_zero_limit S).1 :=
  transfer_structure_embedding_tower_proportionality.ext fun _ => (integral_element_structure.const_eq_set S _).symm

namespace monotone_retraction_structure
variable {j : ℕ} {s : OnePoint K} {c : pair_with_step_bound M} {F : transfer_structure_embedding_tower_proportionality Λ M →o M.Sub Unit} (hF : monotone_retraction_structure j s c F)
include hF

theorem map_contracting (x y : transfer_structure_embedding_tower_proportionality Λ M) : valued_lattice.D1_lt_d (F x) (F y) ≤ valued_lattice.D1_lt_d x y :=
  valued_lattice.monotone_lipschitz_distance_bound F.monotone (fun a b _ => by rw [hF.val, hF.val]) x y

theorem top : F ⊤ = ⊤ := valued_complete_lattice.val_ge_diameter_eq_top (by rw [hF.val, finite_strict_complete_distance.val_eq_M_val, ← transfer_structure_embedding_tower_proportionality.val_eq_M_val (Λ := Λ)]; rfl)
theorem bot_2 : F ⊥ = ⊥ := valued_complete_lattice.nonpositive_implies_bot ((hF.val ⊥).trans_le (valued_complete_lattice.val_bot (L := transfer_structure_embedding_tower_proportionality Λ M)).le)

theorem retraction_gen_action (𝔟 : integral_element_structure M) (h : 𝔟.bdd_above_condition) : F (transfer_structure_embedding_tower_proportionality.gen Λ j 𝔟 h) = gen_sub_def Λ j s c 𝔟 :=
  (hF.gen 0 𝔟 h).trans (iterate_smul_q_zero j s c 𝔟)

theorem ring_hom_agreement_on_vanishing_elements (S : M.Sub Unit) : F (transfer_structure_embedding_tower_proportionality.ring_hom_agreement_on_vanishing_elements Λ S) = c.chain_equals Unit S := by
  rw [eq_gen_const j S, hF.retraction_gen_action]
  exact integral_element_structure.const_submodule (det_nonzero_one_point _) c S

theorem smul_q_invariant_on_sub_unit (i : ℕ) (S : M.Sub Unit) : (c.smul (Λ.q ^ i)).chain_equals Unit S = c.chain_equals Unit S := by
  have e := hF.gen i (integral_element_structure.const S) (integral_element_structure.const_satisfies_with_zero_limit S).1
  rw [← eq_gen_const, hF.ring_hom_agreement_on_vanishing_elements] at e
  exact (integral_element_structure.const_submodule (det_nonzero_one_point _) _ S).symm.trans e.symm

theorem map_bounded_by_sub_unit {A : M.Sub Unit} (hA : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level c.z c.z' A) {x : transfer_structure_embedding_tower_proportionality Λ M} (hx : x ≤ transfer_structure_embedding_tower_proportionality.ring_hom_agreement_on_vanishing_elements Λ A) : F x ≤ A :=
  (F.monotone hx).trans (by rw [hF.ring_hom_agreement_on_vanishing_elements, c.comap_unit_eq_self hA])
end monotone_retraction_structure

end matrix_step_filtration_foundations.monotone_retraction_generator
end entropy_decomposition_determinant
