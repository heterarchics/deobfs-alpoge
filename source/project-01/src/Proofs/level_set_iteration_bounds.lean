import Proofs.sublevel_set_conjectures
import Proofs.periodic_orbit_invariance
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace canonical_height_and_annihilator_conjectures
open MvPolynomial hiding funext
open Matrix height_chain_conjectures Filter
open Module (finrank)
noncomputable section
variable {K : Type} [Field K] [NumberField K] {N e k : ℕ} {f : homogeneous_injective_system K N e} {ε ε' : ℝ}

theorem exponential_growth_implies_leq {a C : ℝ} (e2 : 2 ≤ e) (h : ∀ n, ∃ m, n ≤ m ∧ (e : ℝ) ^ m * a ≤ C) : a ≤ 0 := not_lt.1 fun a0 => by
  obtain ⟨n, hn⟩ := exists_nat_gt (C / a)
  obtain ⟨m, l, h⟩ := h n
  exact (((le_div_iff₀ a0).2 h).trans_lt hn).not_ge (by exact_mod_cast l.trans (Nat.lt_pow_self e2).le)
theorem height_approximation_bounded_error (f : homogeneous_injective_system K N e) : ∃ C, ∀ z, |ht (f.H_det_one z) - e * ht z| ≤ C := by
  obtain ⟨C, h⟩ := E291425.homogeneous_map_logHeight_bounded_error f.F e f.hom f.lie_module_property
  refine ⟨C / finrank ℚ K, fun z => ?_⟩
  rw [ht, ht, ← mul_div_assoc, ← sub_div, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (h z) (number_field_degree_positive K).le
theorem level_set_monotone_canonical_height_and_annihilator_conjectures (h : ε ≤ ε') : sublevel_set f ε ⊆ sublevel_set f ε' := fun _ a => ⟨a.1, a.2.imp fun _ b n => (b n).trans (by gcongr)⟩
theorem iterate_maps_level_set (n : ℕ) (h : (e ^ n : ℕ) * ε ≤ ε') : ∀ x ∈ sublevel_set f ε, (f.subexponential_growth_iterate n).H_det_one x ∈ sublevel_set f ε' := fun x a =>
  level_set_monotone_canonical_height_and_annihilator_conjectures h ⟨homogeneous_injective_system.eval_map_nonzero _ a.1, a.2.imp fun _ b m => by
    rw [homogeneous_injective_system.iterate_morphism_eval, ← Function.iterate_add_apply]
    exact (b _).trans_eq (by push_cast; ring)⟩
theorem iterate_level_set_relation (n : ℕ) (h : (e ^ n : ℕ) * ε ≤ ε') : (f.subexponential_growth_iterate n).rational_point_structure (sublevel_set f ε) (sublevel_set f ε') := fun x a =>
  ⟨1, one_ne_zero, by rw [one_smul]; exact iterate_maps_level_set n h x a⟩
theorem single_step_level_set_relation (h : e * ε ≤ ε') : f.rational_point_structure (sublevel_set f ε) (sublevel_set f ε') := fun x a => by
  simpa [homogeneous_injective_system.iterate_morphism_eval] using iterate_level_set_relation 1 (by rwa [pow_one]) x a
theorem scalar_mul_preserves_level_set_canonical_height_and_annihilator_conjectures {c : K} (h : c ≠ 0) : ∀ x ∈ sublevel_set f ε, c • x ∈ sublevel_set f ε := fun x a => ⟨smul_ne_zero h a.1, a.2.imp fun _ b n => by
  rw [← homogeneous_injective_system.iterate_morphism_eval, homogeneous_injective_system.eval_pair_smul, height_of_unit_vector, normalized_log_height_scalar_invariant _ (pow_ne_zero _ h), homogeneous_injective_system.iterate_morphism_eval]; exact b n⟩
theorem conjugation_level_set_image (u : GL (Fin (N + 1)) K) : sublevel_set (f.conj u u) ε = (u.1 *ᵥ ·) '' sublevel_set f ε := by
  have i := mulVec_injective_iff_isUnit.2 u.isUnit
  ext y
  obtain ⟨x, rfl⟩ := mulVec_surjective_iff_isUnit.2 u.isUnit y
  have s := fun n => Function.Semiconj.iterate_right (f := u.1.mulVec) (fun x => (f.conjugate_apply_x u u x).symm) n x
  refine Iff.trans ?_ i.mem_set_image.symm
  obtain ⟨C, h⟩ := height_approximation_bounded_error (homogeneous_injective_system.linear_map_preserves_reduction u)
  simp only [homogeneous_injective_system.gl_to_linear_map_apply, Nat.cast_one, one_mul, abs_le] at h
  simp only [sublevel_set, Set.mem_ofPred_eq, ← s, i.ne_iff' (mulVec_zero _)]
  exact and_congr_right fun _ => ⟨fun ⟨c, a⟩ => ⟨c + C, fun n => by linarith [a n, (h (f.H_det_one^[n] x)).1]⟩,
    fun ⟨c, a⟩ => ⟨c + C, fun n => by linarith [a n, (h (f.H_det_one^[n] x)).2]⟩⟩
theorem bounded_set_from_height_inequality (e2 : 2 ≤ e) {C : ℝ} (C0 : 0 ≤ C) (h : ∀ z, z ≠ 0 → e * ht z ≤ ht (f.H_det_one z) + C) : main_arithmetic_geometry_results (C + ε) (sublevel_set f ε) := by
  rintro x ⟨a, c, b⟩
  have e1 : (2 : ℝ) ≤ e := by exact_mod_cast e2
  have s : ∀ n, (e : ℝ) ^ n * (ht x - C) ≤ ht (f.H_det_one^[n] x) - C := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      linarith [h _ (homogeneous_injective_system.iterate_morphism_eval f n x ▸ homogeneous_injective_system.eval_map_nonzero _ a), mul_le_mul_of_nonneg_left ih e.cast_nonneg,
        mul_le_mul_of_nonneg_right e1 C0]
  exact ⟨a, sub_nonpos.1 (exponential_growth_implies_leq (C := c) e2 fun n => ⟨n, le_rfl, by linarith [s n, b n]⟩)⟩
theorem level_set_boundedness (e2 : 2 ≤ e) : ∃ U : ℕ, main_arithmetic_geometry_results U (sublevel_set f ε) := by
  obtain ⟨C, h⟩ := height_approximation_bounded_error f
  obtain ⟨U, hU⟩ := exists_nat_ge (C + ε)
  exact ⟨U, fun x a => ⟨a.1, (bounded_set_from_height_inequality e2 ((abs_nonneg _).trans (h 0))
    (fun z _ => neg_le_sub_iff_le_add.1 (abs_le.1 (h z)).1) x a).2.trans hU⟩⟩
theorem iterated_level_set_bound (e2 : 2 ≤ e) {V : ℝ} (kernel_vanishes_on_range_complement : 0 ≤ V) (h : e * ε ≤ ε') (h' : ε ≤ ε') (o : exists_nonvanishing_homogeneous k (sublevel_set f ε') fun x => ht x ≤ V)
    (g : field_data (2 * (height_chain_conjectures.X.lower_half_digit N e + e) + (k + e * k)) (sublevel_set f ε)) : main_arithmetic_geometry_results (const_nat_is_pred N (height_chain_conjectures.X.lower_half_digit N e + e) * (V + 1) + 1) (sublevel_set f 1) :=
  bounded_set_from_height_inequality e2 (by positivity) fun _ => reverse_height_bound (Y := {x ∈ sublevel_set f ε' | ht x ≤ V}) (fun i => by
      obtain ⟨A, -, w⟩ := height_chain_conjectures.X.growack_properties_imply_nullstellensatz_bound f (by omega) (Nat.le_add_right _ _) (isHomogeneous_X_pow i _)
      exact Ideal.mem_span_range_iff_exists_fun.2 ⟨A, w.symm⟩) (fun _ a => a.2.2)
    (g.stab_inter ((o.mono le_rfl (level_set_monotone_canonical_height_and_annihilator_conjectures h') fun _ _ => id).holds_for_and ((single_step_level_set_relation h).pull (by omega) o))) (fun _ a => ⟨a.1.1, a.2.1⟩)
    fun _ a => ⟨a.1.1, a.2⟩

def rigid_polynomial_system.additive_spec_hom_left_component (f : rigid_polynomial_system K N e) : homogeneous_injective_system K N e := ⟨f.F, f.hom, f.lie_module_property⟩
theorem mem_image_under_map (e2 : 2 ≤ e) (f : rigid_polynomial_system K N e) {x : finsupp_zmod_p K N} (x0 : x ≠ 0) : x ∈ sublevel_set f.additive_spec_hom_left_component (f.callahan_height x) := by
  obtain ⟨C, h⟩ := E291425.homogeneous_map_logHeight_bounded_error f.F e f.hom f.lie_module_property
  have C0 := (abs_nonneg _).trans (h 0)
  have e1 : (2 : ℝ) ≤ e := by exact_mod_cast e2
  have p : ∀ n, (0 : ℝ) < e ^ n := fun n => by positivity
  obtain ⟨H, hH⟩ : ∃ H : ℕ → ℝ, H = fun n => Height.logHeight (f.H_det_one^[n] x) := ⟨_, rfl⟩
  replace h : ∀ n, -C ≤ H (n + 1) - e * H n ∧ H (n + 1) - e * H n ≤ C := fun n => by
    simp only [hH, Function.iterate_succ_apply']; exact abs_le.1 (h _)
  have m : Monotone fun n => (H n - C) / e ^ n := monotone_nat_of_le_succ fun n => by
    rw [pow_succ', ← div_div]
    exact div_le_div_of_nonneg_right ((le_div_iff₀ (by linarith)).2
      (by linarith [(h n).1, mul_le_mul_of_nonneg_right e1 C0])) (p n).le
  have a : Antitone fun n => (H n + C) / e ^ n := antitone_nat_of_succ_le fun n => by
    rw [pow_succ', ← div_div]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ (by linarith)).2
      (by linarith [(h n).2, mul_le_mul_of_nonneg_right e1 C0])) (p n).le
  have b : BddAbove (Set.range fun n => (H n - C) / e ^ n) := ⟨_, Set.forall_mem_range.2 fun n =>
    (div_le_div_of_nonneg_right (by linarith) (p n).le).trans (a n.zero_le)⟩
  have t := (tendsto_atTop_ciSup m b).add ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two.trans_le e1)).const_div_atTop C)
  simp only [← add_div, sub_add_cancel, add_zero] at t
  have := fun n => (div_le_iff₀ (p n)).1 ((le_ciSup b n).trans_eq t.limUnder_eq.symm)
  subst hH
  exact ⟨x0, C, fun n => (div_le_self (Height.logHeight_nonneg _) (Nat.one_le_cast.2 Module.finrank_pos)).trans
    (sub_le_iff_le_add.1 (this n))⟩
theorem encard_subset_finset_bound : conj_prop_canonical_height_and_annihilator_conjectures_2 := fun top => by
  refine ⟨fun N δ n d => ?_, fun N δ n d => (top N δ n d).imp fun c h => h.imp fun κ h K _ _ f => ?_⟩
  · obtain ⟨c, κ, h⟩ := top N δ n d
    refine ⟨c + 1, κ, fun K _ _ f => ?_⟩
    have l := Nat.mul_le_mul_right (finrank ℚ K ^ κ) c.le_succ
    have p : (0 : ℝ) < ((c + 1) * finrank ℚ K ^ κ : ℕ) := Nat.cast_pos.2 (mul_pos c.succ_pos (pow_pos Module.finrank_pos _))
    obtain ⟨G, m, a, b, c, z⟩ := not_not.1 (h K f.additive_spec_hom_left_component _ ((mul_inv_le_iff₀ p).2 (by rw [one_mul]; exact Nat.cast_le.2 l)))
    exact ⟨G, m, a, b, c.trans l, fun x y w => by_contra (z x (level_set_monotone_canonical_height_and_annihilator_conjectures
      (((le_div_iff₀' p).2 w).trans_eq (one_div _)) (mem_image_under_map d f y)))⟩
  · obtain ⟨G, m, a, b, c, z⟩ := not_not.1 (h K f.additive_spec_hom_left_component 0 (by simp))
    obtain ⟨U, hU⟩ := periodic_set_is_finite_type (f := f.additive_spec_hom_left_component) d
    exact ⟨G, m, a, b, c, fun x y w => by_contra (z x ⟨y, U, fun n => by
      rw [zero_mul, zero_add, ← homogeneous_injective_system.iterate_morphism_eval]; exact (hU _ (iterate_preserves_periodic_set n x ⟨y, w⟩)).2⟩)⟩

end
end canonical_height_and_annihilator_conjectures
