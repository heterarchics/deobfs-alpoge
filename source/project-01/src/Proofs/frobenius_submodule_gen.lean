module

public import Proofs.one_point_gl_equivariance
public import Proofs.valuation_rank_lattice
public import Proofs.valued_field_monotone_section

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub
namespace matrix_step_filtration_foundations.monotone_retraction_generator
variable {K : Type} [Field K] {Λ : chain_threshold_structure K} {M : finite_strict_complete_distance.{0} K}

theorem smul_z_mul (c : pair_with_step_bound M) (a b : ℕ) : ((c.smul a).smul b).z = (c.smul (b * a)).z := by
  rw [smul_z_component, smul_z_component, smul_z_component, ← mul_smul, Nat.cast_mul]
theorem smul_zprime_mul (c : pair_with_step_bound M) (a b : ℕ) : ((c.smul a).smul b).z' = (c.smul (b * a)).z' := by
  rw [smul_z_prime_component, smul_z_prime_component, smul_z_prime_component, ← mul_smul, Nat.cast_mul]

def gen_sub_def (Λ : chain_threshold_structure K) (f : ℕ) (s : OnePoint K) (c : pair_with_step_bound M) (𝔟 : integral_element_structure M) : M.Sub Unit :=
  𝔟.proj_map_x (one_point_to_matrix_matrix_step_filtration_foundations (Λ.exists_root_extending_independent_tuple f s)) c

theorem gen_sub_well_defined {f : ℕ} {s : OnePoint K} {c c' : pair_with_step_bound M} (𝔟 : integral_element_structure M) (hz : c'.z = c.z) (hz' : c'.z' = c.z') :
    gen_sub_def Λ f s c' 𝔟 = gen_sub_def Λ f s c 𝔟 := congr_on_z_components (det_ne_zero_2 _) 𝔟 hz hz'

theorem gen_sub_smul_q_zero (f : ℕ) (s : OnePoint K) (c : pair_with_step_bound M) (𝔟 : integral_element_structure M) :
    gen_sub_def Λ f s (c.smul (Λ.q ^ 0)) 𝔟 = gen_sub_def Λ f s c 𝔟 :=
  gen_sub_well_defined 𝔟 (by simp [smul_z_component]) (by simp [smul_z_prime_component])

theorem gen_sub_succ_pull (f : ℕ) (s : OnePoint K) (c : pair_with_step_bound M) (𝔟 : integral_element_structure M) :
    gen_sub_def Λ (f + 1) s (c.smul Λ.q) (𝔟.pull Λ) = gen_sub_def Λ f s c 𝔟 := by
  rw [gen_sub_def, integral_element_structure.pull_smul_commutes, Λ.frobenius_up_succ_commutes, gen_sub_def]

variable [Infinite K]

theorem gen_sub_iterate (f k : ℕ) (𝔟 : integral_element_structure M) (h : 𝔟.bdd_above_condition) : ∃ approx_extension_2 h', iteration_data.gen Λ (f + k) approx_extension_2 h' = iteration_data.gen Λ f 𝔟 h ∧
    ∀ s c, gen_sub_def Λ (f + k) s (c.smul (Λ.q ^ k)) approx_extension_2 = gen_sub_def Λ f s c 𝔟 := by
  induction k with
  | zero => exact ⟨𝔟, h, rfl, fun s c => gen_sub_smul_q_zero f s c 𝔟⟩
  | succ k ih =>
    obtain ⟨approx_extension_2, h', e, e'⟩ := ih
    rw [← Nat.add_assoc]
    refine ⟨approx_extension_2.pull Λ, (approx_extension_2.pull_scales Λ).2.1.2 h', by rw [iteration_data.pull_preserves_algebra_map_witt_vector_filtration_main _ h', e], fun s c => ?_⟩
    rw [← e', ← gen_sub_succ_pull (f + k) s]
    exact gen_sub_well_defined _ (by rw [smul_z_mul, pow_succ']) (by rw [smul_zprime_mul, pow_succ'])

def gen_set_at_j (Λ : chain_threshold_structure K) (M : finite_strict_complete_distance.{0} K) (j : ℕ) : Set (iteration_data Λ M) := {x | ∃ i 𝔟 h, x = iteration_data.gen Λ (j + i) 𝔟 h}

theorem element_in_scaled_submodule_generator (j : ℕ) (x : iteration_data Λ M) : x ∈ valued_lattice.epsilon_closure (gen_set_at_j Λ M j) := fun ε hε => by
  obtain ⟨f, 𝔟, h, of_target⟩ := x.2 _ (half_pos hε)
  obtain ⟨approx_extension_2, h', e, -⟩ := gen_sub_iterate (Λ := Λ) f j 𝔟 h
  rw [Nat.add_comm] at e
  exact ⟨iteration_data.gen Λ f 𝔟 h, ⟨f, approx_extension_2, h', e.symm⟩,
    ((iteration_data.dist_le_iff_pointwise x (iteration_data.gen Λ f 𝔟 h) _).2 of_target).trans_lt (half_lt_self hε)⟩

private theorem rel_ineq_gen_vs_scaled (f : ℕ) (s : OnePoint K) (c : pair_with_step_bound M) {𝔟 approx_extension_2 : integral_element_structure M} (h : 𝔟.bdd_above_condition) (h' : approx_extension_2.bdd_above_condition) :
    valued_lattice.rel (gen_sub_def Λ f s c 𝔟) (gen_sub_def Λ f s c approx_extension_2) ≤ valued_lattice.rel (iteration_data.gen Λ f 𝔟 h) (iteration_data.gen Λ f approx_extension_2 h') := by
  have le : gen_sub_def Λ f s c (𝔟.combine_x approx_extension_2) ≤ gen_sub_def Λ f s c 𝔟 ⊓ gen_sub_def Λ f s c approx_extension_2 :=
    le_inf (integral_element_structure.basis_transform_monotone c (integral_element_structure.le_iff_forall_b_le.2 fun _ => inf_le_left)) (integral_element_structure.basis_transform_monotone c (integral_element_structure.le_iff_forall_b_le.2 fun _ => inf_le_right))
  have := finite_strict_complete_distance.rank_mono_2 le
  rw [gen_sub_def, integral_element_structure.swap_image_rank_one (det_ne_zero_2 _)] at this
  rw [valued_lattice.rel, valued_lattice.rel, ← iteration_data.gen_inf_distributes, iteration_data.gen_val_eq_basis_val, iteration_data.gen_val_eq_basis_val, finite_strict_complete_distance.val_unfold, finite_strict_complete_distance.val_unfold]
  rw [gen_sub_def, integral_element_structure.swap_image_rank_one (det_ne_zero_2 _), ← gen_sub_def]
  linarith

structure monotone_retraction_structure (j : ℕ) (s : OnePoint K) (c : pair_with_step_bound M) (F : iteration_data Λ M →o M.Sub Unit) : Prop where
  val : ∀ x, val (F x) = val x
  gen : ∀ i 𝔟 h, F (iteration_data.gen Λ (j + i) 𝔟 h) = gen_sub_def Λ (j + i) s (c.smul (Λ.q ^ i)) 𝔟

theorem exists_monotone_retraction_monotone_retraction_generator (j : ℕ) (s : OnePoint K) (c : pair_with_step_bound M) : ∃ F : iteration_data Λ M →o M.Sub Unit, monotone_retraction_structure j s c F := by
  let P : iteration_data Λ M → M.Sub Unit → Prop := fun x S =>
    ∃ i 𝔟 h, x = iteration_data.gen Λ (j + i) 𝔟 h ∧ S = gen_sub_def Λ (j + i) s (c.smul (Λ.q ^ i)) 𝔟
  have lift : ∀ {i 𝔟 h} (k : ℕ), ∃ approx_extension_2 h', iteration_data.gen Λ (j + i) 𝔟 h = iteration_data.gen Λ (j + (i + k)) approx_extension_2 h' ∧
      gen_sub_def Λ (j + i) s (c.smul (Λ.q ^ i)) 𝔟 = gen_sub_def Λ (j + (i + k)) s (c.smul (Λ.q ^ (i + k))) approx_extension_2 := by
    intro i 𝔟 h k
    obtain ⟨approx_extension_2, h', e, e'⟩ := gen_sub_iterate (Λ := Λ) (j + i) k 𝔟 h
    refine ⟨approx_extension_2, h', by rw [← e, Nat.add_assoc], ?_⟩
    rw [← e', Nat.add_assoc]
    exact gen_sub_well_defined _ (by rw [smul_z_mul, pow_add, mul_comm]) (by rw [smul_zprime_mul, pow_add, mul_comm])
  refine (valued_lattice.exists_monotone_section_preserving_valuation (P := P) ?_ ?_ ?_).imp fun F hF =>
    ⟨hF.2, fun i 𝔟 h => hF.1 _ _ ⟨i, 𝔟, h, rfl, rfl⟩⟩
  · rintro _ _ _ _ ⟨i, 𝔟, h, rfl, rfl⟩ ⟨k, approx_extension_2, h', rfl, rfl⟩
    obtain ⟨𝔠, _, e₁, e₂⟩ := lift (i := i) (h := h) k
    obtain ⟨h_lift_witness, _, e₁', e₂'⟩ := lift (i := k) (h := h') i
    rw [e₁, e₂, e₁', e₂', Nat.add_comm k i]
    exact rel_ineq_gen_vs_scaled _ _ _ _ _
  · intro x ε hε
    obtain ⟨_, ⟨i, 𝔟, h, rfl⟩, of_target⟩ := element_in_scaled_submodule_generator j x ε hε
    exact ⟨_, ⟨_, i, 𝔟, h, rfl, rfl⟩, of_target⟩
  · rintro _ _ ⟨i, 𝔟, h, rfl, rfl⟩
    rw [iteration_data.gen_val_eq_basis_val, finite_strict_complete_distance.val_unfold, gen_sub_def, integral_element_structure.swap_image_rank_one (det_ne_zero_2 _)]

theorem monotone_valuation_uniqueness (j : ℕ) {L : Type*} [valued_complete_lattice L] {F G : iteration_data Λ M → L} (hF : Monotone F) (hG : Monotone G)
    (fiber_measure_def : ∀ x, val (F x) = val x) (eval_all_zero : ∀ x, val (G x) = val x)
    (h : ∀ i 𝔟 h, F (iteration_data.gen Λ (j + i) 𝔟 h) = G (iteration_data.gen Λ (j + i) 𝔟 h)) (x : iteration_data Λ M) : F x = G x :=
  valued_lattice.lipschitz_extension_to_linear (element_in_scaled_submodule_generator j) (valued_lattice.sub_map_distance_le hF fiber_measure_def) (valued_lattice.sub_map_distance_le hG eval_all_zero)
    (by rintro _ ⟨i, 𝔟, h', rfl⟩; exact h i 𝔟 h') x

theorem sup_gen_decomposition (f : ℕ) (S : M.Sub Unit) : iteration_data.const_nat_is_pred Λ S = iteration_data.gen Λ f (integral_element_structure.const S) (integral_element_structure.const_bounded_density_zero S).1 :=
  iteration_data.ext fun _ => (integral_element_structure.const_eval_eq S _).symm

namespace monotone_retraction_structure
variable {j : ℕ} {s : OnePoint K} {c : pair_with_step_bound M} {F : iteration_data Λ M →o M.Sub Unit} (hF : monotone_retraction_structure j s c F)
include hF

theorem pt_bound_by_dist (x y : iteration_data Λ M) : valued_lattice.discr_abs_ge_one (F x) (F y) ≤ valued_lattice.discr_abs_ge_one x y := valued_lattice.sub_map_distance_le F.mono hF.val x y

theorem top : F ⊤ = ⊤ := valued_complete_lattice.val_ge_diameter_eq_top ((hF.val ⊤).trans iteration_data.val_eq_M_val).ge

theorem app_bot : F ⊥ = ⊥ := step_function_structure_entropy_decomposition_determinant.map_bot_is_bot_orthogonal_pair_lattice_steps F hF.val

theorem retraction_gen_action (𝔟 : integral_element_structure M) (h : 𝔟.bdd_above_condition) : F (iteration_data.gen Λ j 𝔟 h) = gen_sub_def Λ j s c 𝔟 :=
  (hF.gen 0 𝔟 h).trans (gen_sub_smul_q_zero j s c 𝔟)

theorem const_nat_is_pred (S : M.Sub Unit) : F (iteration_data.const_nat_is_pred Λ S) = c.pair_filter_map Unit S := by
  rw [sup_gen_decomposition j, hF.retraction_gen_action, gen_sub_def, integral_element_structure.const_lattice_transform (det_ne_zero_2 _)]

theorem smul_power_invariance (i : ℕ) (S : M.Sub Unit) : (c.smul (Λ.q ^ i)).pair_filter_map Unit S = c.pair_filter_map Unit S := by
  rw [← hF.const_nat_is_pred, sup_gen_decomposition (j + i), hF.gen, gen_sub_def, integral_element_structure.const_lattice_transform (det_ne_zero_2 _)]

theorem retraction_bound_by_submodule {A : M.Sub Unit} (hA : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level c.z c.z' A) {x : iteration_data Λ M} (hx : x ≤ iteration_data.const_nat_is_pred Λ A) : F x ≤ A :=
  (F.mono hx).trans_eq ((hF.const_nat_is_pred A).trans (c.comap_unit_eq_self hA))
end monotone_retraction_structure

end matrix_step_filtration_foundations.monotone_retraction_generator
end entropy_decomposition_determinant
