module
public import Proofs.truncation_ergodic_convergence
public import Proofs.submodule_lattice_ops

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub
namespace matrix_step_filtration_foundations.shifted_submodule_hilbert_sieve
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

def step_at_integer (z : M.F) (m : ℤ) : M.Sub Unit := z.step m

theorem step_at_integer_antitone (z : M.F) : Antitone (step_at_integer z) := fun _ _ h => z.anti (Int.cast_le.2 h)

theorem step_eq_of_int (z : M.F) {a : ℝ} {m : ℤ} (h : a = m) : z.step a = step_at_integer z m := by rw [h]; rfl
theorem step_eq_top_below_range {z : M.F} {R : ℕ} (h : is_step_function_matrix_step_filtration_foundations z R) {m : ℤ} (hm : m ≤ -R) : step_at_integer z m = ⊤ :=
  top_unique (h.2.1.symm.le.trans (z.anti (by exact_mod_cast hm)))
theorem step_eq_bot_above_range {z : M.F} {R : ℕ} (h : is_step_function_matrix_step_filtration_foundations z R) {m : ℤ} (hm : (R : ℤ) < m) : step_at_integer z m = ⊥ := by
  have hm' : (R : ℤ) + 1 ≤ m := Int.add_one_le_iff.2 hm
  exact eq_bot_iff.2 ((z.anti (by exact_mod_cast hm')).trans h.2.2.le)

private theorem unit_submodule_const_map_eq_id (A : M.Sub Unit) : (singletons_iInf fun _ : Unit => A) = A :=
  Subtype.ext (Submodule.ext fun x => (pi_mem_iff_forall _ x).trans ⟨fun h => h (), fun h _ => h⟩)

variable (c : pair_with_step_bound M)

def swap : pair_with_step_bound M := ⟨c.z', c.z, c.R, (op_commutativity _ _).trans c.top_relation, c.pair_snd_has_int_bound⟩

def choose_linear_map (m : ℤ) : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra := c.idempotent_step_decomposition.choose m

def probability_x (m : ℤ) : M.W →ₗ[K] M.W := (choose_linear_map c m).1
theorem idempotent_apply_apply (m : ℤ) (w : M.W) : (choose_linear_map c m).1 w = probability_x c m w := rfl
theorem projection_idempotent_shifted_submodule_hilbert_sieve (m : ℤ) (w : M.W) : probability_x c m (probability_x c m w) = probability_x c m w :=
  LinearMap.congr_fun (congrArg Subtype.val (c.idempotent_step_decomposition.choose_spec.1 m)) w
theorem projection_orthogonal {l m : ℤ} (h : l ≠ m) (w : M.W) : probability_x c l (probability_x c m w) = 0 :=
  LinearMap.congr_fun (congrArg Subtype.val (c.idempotent_step_decomposition.choose_spec.2.1 l m h)) w
theorem prob_sums_to_one (w : M.W) : ∑ m ∈ Finset.Icc (-(c.R : ℤ)) c.R, probability_x c m w = w := by
  have h := LinearMap.congr_fun (congrArg Subtype.val c.idempotent_step_decomposition.choose_spec.2.2.1) w
  simpa [probability_x, choose_linear_map, LinearMap.sum_apply] using h

private theorem projection_in_step_intersection (m : ℤ) (w : M.W) : probability_x c m w ∈ (c.z.step m ⊓ c.z'.step (-m)).submodule_of_sub := by
  rw [← c.idempotent_step_decomposition.choose_spec.2.2.2.1 m]
  exact image_mem_iff_preimage.2 ⟨w, carrier_top_is_universal w, rfl⟩
theorem projection_in_step_z (m : ℤ) (w : M.W) : probability_x c m w ∈ (step_at_integer c.z m).submodule_of_sub := (mem_inf_sub_unit_to_submodule_iff.1 (projection_in_step_intersection c m w)).1
theorem projection_in_step_zprime (m : ℤ) (w : M.W) : probability_x c m w ∈ (step_at_integer c.z' (-m)).submodule_of_sub := by
  simpa [step_at_integer] using (mem_inf_sub_unit_to_submodule_iff.1 (projection_in_step_intersection c m w)).2

private theorem choose_submodule_disjointness {l m : ℤ} (h : l ≠ m) :
    Sub.sub_map_by_endomorphism (c.idempotent_step_decomposition.choose m) (⊤ : M.Sub Unit) ≤ Sub.sub_comap_by_endomorphism (choose_linear_map c l) ⊥ :=
  injective_order fun _ hw => by
    obtain ⟨v, -, rfl⟩ := image_mem_iff_preimage.1 hw
    exact carrier_bot_iff_eq_zero.2 (projection_orthogonal c h v)

variable {c} {m : ℤ} {w : M.W}
theorem carrier_mem_iff_vanishing_below : w ∈ (step_at_integer c.z m).submodule_of_sub ↔ ∀ l < m, probability_x c l w = 0 := by
  refine ⟨fun h l hl => ?_, fun h => ?_⟩
  · have hle : step_at_integer c.z m ≤ Sub.sub_comap_by_endomorphism (choose_linear_map c l) ⊥ := by
      rw [step_at_integer, c.idempotent_step_decomposition.choose_spec.2.2.2.2.1 m]
      exact iSup₂_le fun i hi => choose_submodule_disjointness c (by omega)
    exact carrier_bot_iff_eq_zero.1 (sub_le_implies_sub_le hle h)
  · rw [← prob_sums_to_one c w]
    refine Submodule.sum_mem _ fun i _ => ?_
    rcases lt_or_ge i m with hi | hi
    · rw [h i hi]
      exact Submodule.zero_mem _
    · exact sub_le_implies_sub_le (step_at_integer_antitone c.z hi) (projection_in_step_z c i w)
theorem carrier_mem_iff_vanishing_above : w ∈ (step_at_integer c.z' (-m)).submodule_of_sub ↔ ∀ l > m, probability_x c l w = 0 := by
  refine ⟨fun h l hl => ?_, fun h => ?_⟩
  · have hle : step_at_integer c.z' (-m) ≤ Sub.sub_comap_by_endomorphism (choose_linear_map c l) ⊥ := by
      rw [step_at_integer, Int.cast_neg, c.idempotent_step_decomposition.choose_spec.2.2.2.2.2.1 m]
      exact iSup₂_le fun i hi => choose_submodule_disjointness c (by omega)
    exact carrier_bot_iff_eq_zero.1 (sub_le_implies_sub_le hle h)
  · rw [← prob_sums_to_one c w]
    refine Submodule.sum_mem _ fun i _ => ?_
    rcases lt_or_ge m i with hi | hi
    · rw [h i hi]
      exact Submodule.zero_mem _
    · exact sub_le_implies_sub_le (step_at_integer_antitone c.z' (neg_le_neg hi)) (projection_in_step_zprime c i w)

theorem eq_of_coeff_agree_on_range {w' : M.W} (h : ∀ l, -(c.R : ℤ) ≤ l → l ≤ c.R → probability_x c l w = probability_x c l w') : w = w' := by
  rw [← prob_sums_to_one c w, ← prob_sums_to_one c w']
  exact Finset.sum_congr rfl fun l hl => h l (Finset.mem_Icc.1 hl).1 (Finset.mem_Icc.1 hl).2
theorem coeff_vanishes_above_radius (h : (c.R : ℤ) < m) (w : M.W) : probability_x c m w = 0 := by
  have hw := projection_in_step_z c m w
  rwa [step_eq_bot_above_range c.int h, carrier_bot_iff_eq_zero] at hw
theorem coeff_vanishes_below_neg_radius (h : m < -(c.R : ℤ)) (w : M.W) : probability_x c m w = 0 := by
  have hw := projection_in_step_zprime c m w
  rwa [step_eq_bot_above_range c.pair_snd_has_int_bound (by omega), carrier_bot_iff_eq_zero] at hw

theorem intersection_of_adjacent_submodules_is_zero (h : w ∈ (step_at_integer c.z (m + 1)).submodule_of_sub) (h' : w ∈ (step_at_integer c.z' (-m)).submodule_of_sub) : w = 0 :=
  eq_of_coeff_agree_on_range (c := c) fun l _ _ => by
    rw [map_zero]
    rcases lt_or_ge l (m + 1) with hl | hl
    exacts [carrier_mem_iff_vanishing_below.1 h l hl, carrier_mem_iff_vanishing_above.1 h' l (by omega)]
theorem subtract_coeff_stays_in_next_submodule (h : w ∈ (step_at_integer c.z m).submodule_of_sub) : w - probability_x c m w ∈ (step_at_integer c.z (m + 1)).submodule_of_sub :=
  carrier_mem_iff_vanishing_below.2 fun l hl => by
    rw [map_sub]
    rcases eq_or_ne l m with rfl | kernel_nonzero_2
    · rw [projection_idempotent_shifted_submodule_hilbert_sieve, sub_self]
    · rw [projection_orthogonal c kernel_nonzero_2, carrier_mem_iff_vanishing_below.1 h l (by omega), sub_zero]
theorem subtract_coeff_stays_in_dual_next (h : w ∈ (step_at_integer c.z' (-m)).submodule_of_sub) : w - probability_x c m w ∈ (step_at_integer c.z' (-(m - 1))).submodule_of_sub :=
  carrier_mem_iff_vanishing_above.2 fun l hl => by
    rw [map_sub]
    rcases eq_or_ne l m with rfl | kernel_nonzero_2
    · rw [projection_idempotent_shifted_submodule_hilbert_sieve, sub_self]
    · rw [projection_orthogonal c kernel_nonzero_2, carrier_mem_iff_vanishing_above.1 h l (by omega), sub_zero]

theorem coeff_idempotent_on_intersection (h : w ∈ (step_at_integer c.z m).submodule_of_sub) (h' : w ∈ (step_at_integer c.z' (-m)).submodule_of_sub) : probability_x c m w = w :=
  eq_of_coeff_agree_on_range (c := c) fun l _ _ => by
    rcases lt_trichotomy l m with hl | rfl | hl
    · rw [projection_orthogonal c hl.ne, carrier_mem_iff_vanishing_below.1 h l hl]
    · exact projection_idempotent_shifted_submodule_hilbert_sieve c _ w
    · rw [projection_orthogonal c hl.ne', carrier_mem_iff_vanishing_above.1 h' l hl]
theorem swap_invariant_pairing {S : M.Sub Unit} : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (swap c).z (swap c).z' S ↔ step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level c.z c.z' S :=
  Iff.of_eq (congrArg (· = (0 : ℝ)) (add_comm _ _))

theorem as_supremum_formula (c : pair_with_step_bound M) (S : M.Sub Unit) :
    c.chain_equals Unit S = ⨆ m : ℤ, ((S ⊓ step_at_integer c.z m) ⊔ step_at_integer c.z (m + 1)) ⊓ step_at_integer c.z' (-m) := by
  delta pair_with_step_bound.chain_equals
  simp only [unit_submodule_const_map_eq_id, step_at_integer, Int.cast_add, Int.cast_one, Int.cast_neg]

theorem coeff_maps_into {S : M.Sub Unit} (h : w ∈ S.submodule_of_sub) (h' : w ∈ (step_at_integer c.z m).submodule_of_sub) : probability_x c m w ∈ (c.chain_equals Unit S).submodule_of_sub := by
  rw [as_supremum_formula]
  refine sub_le_implies_sub_le (le_iSup (fun m : ℤ => ((S ⊓ step_at_integer c.z m) ⊔ step_at_integer c.z (m + 1)) ⊓ step_at_integer c.z' (-m)) m)
    (mem_inf_sub_unit_to_submodule_iff.2 ⟨mem_sup_iff_exists_sub_submodule_lattice_operations_3.2 ⟨w, mem_inf_sub_unit_to_submodule_iff.2 ⟨h, h'⟩, ?_⟩, projection_in_step_zprime c m w⟩)
  rw [← neg_sub]
  exact Submodule.neg_mem _ (subtract_coeff_stays_in_next_submodule h')

end matrix_step_filtration_foundations.shifted_submodule_hilbert_sieve
end entropy_decomposition_determinant
