import Proofs.lattice_matrix_transfer
import Proofs.matrix_linear_map_lift
import Proofs.matrix_tor_preserves
import Proofs.lie_algebra_pos_def
import Proofs.matrix_submodule_closure
import Proofs.diophantine_approximation_bound

set_option autoImplicit false
noncomputable section
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace complex_torus_lattice.P.trace_form_and_centralizer

variable {g : ℕ}

theorem toR_preserves_matrix_mul (a b : matrix_quadratic_form_bounds.real_matrix g ℚ) : matrix_quadratic_form_bounds.toR (a * b) = matrix_quadratic_form_bounds.toR a * matrix_quadratic_form_bounds.toR b := by
  ext i j; simp [matrix_quadratic_form_bounds.toR, Matrix.mul_apply]

theorem toR_trace (a : matrix_quadratic_form_bounds.real_matrix g ℚ) : (matrix_quadratic_form_bounds.toR a).trace = (a.trace : ℝ) := by
  simp [matrix_quadratic_form_bounds.toR, Matrix.trace]

theorem toR_add (a b : matrix_quadratic_form_bounds.real_matrix g ℚ) : matrix_quadratic_form_bounds.toR (a + b) = matrix_quadratic_form_bounds.toR a + matrix_quadratic_form_bounds.toR b := by
  ext i j; simp [matrix_quadratic_form_bounds.toR]

theorem toR_smul (r : ℚ) (a : matrix_quadratic_form_bounds.real_matrix g ℚ) : matrix_quadratic_form_bounds.toR (r • a) = (r : ℝ) • matrix_quadratic_form_bounds.toR a := by
  ext i j; simp [matrix_quadratic_form_bounds.toR]

theorem toR_zero : matrix_quadratic_form_bounds.toR (0 : matrix_quadratic_form_bounds.real_matrix g ℚ) = 0 := by
  ext i j; simp [matrix_quadratic_form_bounds.toR]

theorem greedy_orthogonal_outside (S : Set (matrix_quadratic_form_bounds.real_matrix g ℚ)) (w : matrix_quadratic_form_bounds.real_matrix g ℚ) (h : ∀ a ∈ S, (w * a).trace = 0) :
    ∀ Z ∈ matrix_quadratic_form_bounds.real_span_of_rational_set S, (matrix_quadratic_form_bounds.toR w * Z).trace = 0 := by
  intro Z morphism_evaluation_at_points
  induction morphism_evaluation_at_points using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    change (matrix_quadratic_form_bounds.toR w * matrix_quadratic_form_bounds.toR a).trace = 0
    rw [← toR_preserves_matrix_mul, toR_trace, h a ha, Rat.cast_zero]
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.mul_add, Matrix.trace_add, hx, hy, add_zero]
  | smul c x _ hx => rw [Matrix.mul_smul, Matrix.trace_smul, hx, smul_zero]

theorem independent_family_Z (S : Set (matrix_quadratic_form_bounds.real_matrix g ℚ)) (z : matrix_quadratic_form_bounds.real_matrix g ℚ) (h : ∀ b ∈ S, z * b = b * z) :
    ∀ Y ∈ matrix_quadratic_form_bounds.real_span_of_rational_set S, Y * matrix_quadratic_form_bounds.toR z = matrix_quadratic_form_bounds.toR z * Y := by
  intro Y hY
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, hb, rfl⟩ := hx
    change matrix_quadratic_form_bounds.toR b * matrix_quadratic_form_bounds.toR z = matrix_quadratic_form_bounds.toR z * matrix_quadratic_form_bounds.toR b
    rw [← toR_preserves_matrix_mul, ← toR_preserves_matrix_mul, h b hb]
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.add_mul, Matrix.mul_add, hx, hy]
  | smul c x _ hx => rw [Matrix.smul_mul, Matrix.mul_smul, hx]

theorem nilpotent_ideal_membership {𝔩 : matrix_quadratic_form_bounds.Lie g} {τ : matrix_quadratic_form_bounds.valuation_ring_structure g} (hs : τ ∈ matrix_quadratic_form_bounds.symm_implies g) (homogeneous_submodule_as_span : matrix_quadratic_form_bounds.anti_commuting_with_J 𝔩)
    (hc : matrix_quadratic_form_bounds.cast_to_complex τ ∈ matrix_quadratic_form_bounds.real_span_lie 𝔩) : matrix_quadratic_form_bounds.compatible_tau_lie 𝔩 τ :=
  ⟨hs, homogeneous_submodule_as_span, fun A hA => ((matrix_quadratic_form_bounds.real_lie_algebra_axiom_main g).2.2 𝔩).2.2.1 _ hc _ ((((matrix_quadratic_form_bounds.real_lie_algebra_axiom_main g).2.2 𝔩).2.1 A).2 hA)⟩

theorem lie_module_property {𝔩 : matrix_quadratic_form_bounds.Lie g} {τ : matrix_quadratic_form_bounds.valuation_ring_structure g} (hN : matrix_quadratic_form_bounds.compatible_tau_lie 𝔩 τ) {w : matrix_quadratic_form_bounds.real_matrix g ℚ} (hw : w ∈ 𝔩)
    (h : ∀ a ∈ 𝔩, (w * a).trace = 0) : w = 0 := by
  have h1 := (matrix_quadratic_form_bounds.lie_algebra_invariant_properties_main g 𝔩 τ hN).2.1 (matrix_quadratic_form_bounds.toR w) ((((matrix_quadratic_form_bounds.real_lie_algebra_axiom_main g).2.2 𝔩).2.1 w).2 hw)
    (greedy_orthogonal_outside (𝔩 : Set (matrix_quadratic_form_bounds.real_matrix g ℚ)) w h)
  ext i j
  have := congrArg (fun M => M i j) h1
  simpa [matrix_quadratic_form_bounds.toR] using this

theorem loc_scale {ι : Type} [Fintype ι] (a : Matrix ι ι ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∃ A : Matrix ι ι ℤ, (d : ℚ) • a = A.map (Int.cast : ℤ → ℚ) := by
  classical
  have hd : ∀ i j, (a i j).den ∣ ∏ p : ι × ι, (a p.1 p.2).den := fun i j =>
    Finset.dvd_prod_of_mem (fun p : ι × ι => (a p.1 p.2).den) (Finset.mem_univ (i, j))
  refine ⟨∏ p : ι × ι, (a p.1 p.2).den, Finset.prod_pos fun p _ => (a p.1 p.2).den_pos,
    Matrix.of fun i j => (((∏ p : ι × ι, (a p.1 p.2).den) / (a i j).den : ℕ) : ℤ) * (a i j).num, ?_⟩
  ext i j
  simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul]
  have e : ((∏ p : ι × ι, (a p.1 p.2).den : ℕ) : ℚ) =
      (((∏ p : ι × ι, (a p.1 p.2).den) / (a i j).den : ℕ) : ℚ) * (a i j).den := by
    rw [← Nat.cast_mul, Nat.div_mul_cancel (hd i j)]
  rw [e, mul_assoc, mul_comm ((a i j).den : ℚ) (a i j), Rat.mul_den_eq_num, Int.cast_mul, Int.cast_natCast]

theorem decode_list_nat {τ : matrix_quadratic_form_bounds.valuation_ring_structure g} (hN : matrix_quadratic_form_bounds.compatible_tau_lie (matrix_quadratic_form_bounds.minimal_sub_object τ) τ) (a : matrix_quadratic_form_bounds.real_matrix g ℚ) :
    ∃ n : ℕ, 0 < n ∧ ∃ m ∈ matrix_quadratic_form_bounds.minimal_sub_object τ, ∀ y ∈ matrix_quadratic_form_bounds.minimal_sub_object τ, (((n : ℚ) • a - m) * y).trace = 0 := by
  have P := matrix_quadratic_form_bounds.lie_algebra_invariant_properties_main g _ τ hN
  obtain ⟨N, hN'⟩ := P.2.2.1
  obtain ⟨v, cons_le_sum_pairs, ratio_le_sum_cross⟩ := (P.2.2.2.1 N).1 hN'
  obtain ⟨d, hd, A, hA⟩ := loc_scale a
  have hA' : (d : ℚ) • a = matrix_quadratic_form_bounds.int_to_rat_matrix A := hA
  obtain ⟨h1, h2⟩ := ratio_le_sum_cross A
  refine ⟨N * d, Nat.mul_pos cons_le_sum_pairs hd, _, h1, fun y hy => ?_⟩
  rw [Nat.cast_mul, ← smul_smul, hA']
  exact h2 y hy

def mv_poly_zero_coeff (𝔥 : matrix_quadratic_form_bounds.Lie g) : Submodule ℚ (matrix_quadratic_form_bounds.real_matrix g ℚ) where
  carrier := {x | ∀ y ∈ 𝔥, x * y = y * x}
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    intro y hy
    rw [Matrix.add_mul, Matrix.mul_add, ha y hy, hb y hy]
  zero_mem' := by simp
  smul_mem' := fun r x hx => by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    intro y hy
    rw [Matrix.smul_mul, Matrix.mul_smul, hx y hy]

theorem centralizer_as_orthogonal_complement (𝔥 : matrix_quadratic_form_bounds.Lie g) : (mv_poly_zero_coeff 𝔥 : Set (matrix_quadratic_form_bounds.real_matrix g ℚ)) =
    bilinear_form_shift_operator.commutator_set (𝔥.toSubmodule : Set (matrix_quadratic_form_bounds.real_matrix g ℚ)) ((⊥ : Submodule ℚ (matrix_quadratic_form_bounds.real_matrix g ℚ)) : Set (matrix_quadratic_form_bounds.real_matrix g ℚ)) := by
  ext x
  show (∀ y ∈ 𝔥, x * y = y * x) ↔ ∀ y ∈ (𝔥.toSubmodule : Set (matrix_quadratic_form_bounds.real_matrix g ℚ)),
    x * y - y * x ∈ ((⊥ : Submodule ℚ (matrix_quadratic_form_bounds.real_matrix g ℚ)) : Set (matrix_quadratic_form_bounds.real_matrix g ℚ))
  simp [sub_eq_zero]

def center_submodule (𝔥 : matrix_quadratic_form_bounds.Lie g) : Submodule ℚ (matrix_quadratic_form_bounds.real_matrix g ℚ) := 𝔥.toSubmodule ⊓ mv_poly_zero_coeff 𝔥

def off_diagonal_block (𝔥 : matrix_quadratic_form_bounds.Lie g) (τ : matrix_quadratic_form_bounds.valuation_ring_structure g) : Submodule ℚ (matrix_quadratic_form_bounds.real_matrix g ℚ) where
  carrier := {z | z ∈ center_submodule 𝔥 ∧ (matrix_quadratic_form_bounds.cast_to_complex τ * matrix_quadratic_form_bounds.toR z).trace = 0}
  add_mem' := fun {a b} ha hb =>
    ⟨add_mem ha.1 hb.1, by rw [toR_add, Matrix.mul_add, Matrix.trace_add, ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨zero_mem _, by rw [toR_zero, Matrix.mul_zero, Matrix.trace_zero]⟩
  smul_mem' := fun r z hz =>
    ⟨Submodule.smul_mem _ r hz.1, by rw [toR_smul, Matrix.mul_smul, Matrix.trace_smul, hz.2, smul_zero]⟩

theorem trace_zero_center_mem_conditions {𝔥 : matrix_quadratic_form_bounds.Lie g} {τ : matrix_quadratic_form_bounds.valuation_ring_structure g} {z : matrix_quadratic_form_bounds.real_matrix g ℚ} (h : z ∈ off_diagonal_block 𝔥 τ) :
    z ∈ 𝔥 ∧ (∀ b ∈ 𝔥, z * b = b * z) ∧ (matrix_quadratic_form_bounds.cast_to_complex τ * matrix_quadratic_form_bounds.toR z).trace = 0 :=
  ⟨(Submodule.mem_inf.1 h.1).1, (Submodule.mem_inf.1 h.1).2, h.2⟩

def pp (U : Submodule ℚ (matrix_quadratic_form_bounds.real_matrix g ℚ)) : Submodule ℚ (matrix_quadratic_form_bounds.real_matrix g ℚ) where
  carrier := {x | ∀ y ∈ U, (x * y).trace = 0}
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    intro y hy
    rw [Matrix.add_mul, Matrix.trace_add, ha y hy, hb y hy, add_zero]
  zero_mem' := by simp
  smul_mem' := fun r x hx => by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    intro y hy
    rw [Matrix.smul_mul, Matrix.trace_smul, hx y hy, smul_zero]

def step_indicator_diff_orthogonal_pair_lattice_steps (𝔥 : matrix_quadratic_form_bounds.Lie g) (z : matrix_quadratic_form_bounds.real_matrix g ℚ) (hz : ∀ b ∈ 𝔥, z * b = b * z) : matrix_quadratic_form_bounds.Lie g where
  carrier := {x | x ∈ 𝔥 ∧ (x * z).trace = 0}
  add_mem' := fun {a b} ha hb =>
    ⟨add_mem ha.1 hb.1, by rw [Matrix.add_mul, Matrix.trace_add, ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨zero_mem _, by simp⟩
  smul_mem' := fun r x hx =>
    ⟨𝔥.smul_mem r hx.1, by rw [Matrix.smul_mul, Matrix.trace_smul, hx.2, smul_zero]⟩
  lie_mem' := fun {x y} hx hy => ⟨𝔥.lie_mem hx.1 hy.1, by
    rw [Ring.lie_def, Matrix.sub_mul, Matrix.trace_sub, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.trace_mul_comm y, Matrix.mul_assoc, hz y hy.1, sub_self]⟩

theorem mem_trace_lie_subalgebra {𝔥 : matrix_quadratic_form_bounds.Lie g} {τ : matrix_quadratic_form_bounds.valuation_ring_structure g} (hc : matrix_quadratic_form_bounds.cast_to_complex τ ∈ matrix_quadratic_form_bounds.real_span_lie 𝔥) {z : matrix_quadratic_form_bounds.real_matrix g ℚ}
    (hz : ∀ b ∈ 𝔥, z * b = b * z) (ht : (matrix_quadratic_form_bounds.cast_to_complex τ * matrix_quadratic_form_bounds.toR z).trace = 0) :
    matrix_quadratic_form_bounds.cast_to_complex τ ∈ matrix_quadratic_form_bounds.real_span_lie (step_indicator_diff_orthogonal_pair_lattice_steps 𝔥 z hz) := by
  obtain ⟨T, hT⟩ := ((matrix_quadratic_form_bounds.real_lie_algebra_axiom_main g).1 𝔥.toSubmodule).2
  have e1 : (𝔥 : Set (matrix_quadratic_form_bounds.real_matrix g ℚ)) = {A | ∀ B ∈ (T : Set (matrix_quadratic_form_bounds.real_matrix g ℚ)), (B * A).trace = 0} :=
    Set.ext hT
  have e2 : ((step_indicator_diff_orthogonal_pair_lattice_steps 𝔥 z hz : matrix_quadratic_form_bounds.Lie g) : Set (matrix_quadratic_form_bounds.real_matrix g ℚ)) =
      {A | ∀ B ∈ insert z (T : Set (matrix_quadratic_form_bounds.real_matrix g ℚ)), (B * A).trace = 0} := by
    ext A
    have hA := hT A
    simp only [LieSubalgebra.mem_toSubmodule] at hA
    show (A ∈ 𝔥 ∧ (A * z).trace = 0) ↔ ∀ B ∈ insert z (T : Set (matrix_quadratic_form_bounds.real_matrix g ℚ)), (B * A).trace = 0
    rw [Set.forall_mem_insert, hA, Matrix.trace_mul_comm A z]
    exact and_comm
  have h1 : matrix_quadratic_form_bounds.cast_to_complex τ ∈ matrix_quadratic_form_bounds.real_span_of_rational_set {A | ∀ B ∈ (T : Set (matrix_quadratic_form_bounds.real_matrix g ℚ)), (B * A).trace = 0} := by
    rw [← e1]; exact hc
  rw [(matrix_quadratic_form_bounds.real_lie_algebra_axiom_main g).2.1] at h1
  show matrix_quadratic_form_bounds.cast_to_complex τ ∈ matrix_quadratic_form_bounds.real_span_of_rational_set ((step_indicator_diff_orthogonal_pair_lattice_steps 𝔥 z hz : matrix_quadratic_form_bounds.Lie g) : Set (matrix_quadratic_form_bounds.real_matrix g ℚ))
  rw [e2, (matrix_quadratic_form_bounds.real_lie_algebra_axiom_main g).2.1, Set.forall_mem_insert]
  exact ⟨by rw [Matrix.trace_mul_comm]; exact ht, h1⟩

theorem k_bound_le {𝔥 : matrix_quadratic_form_bounds.Lie g} {τ : matrix_quadratic_form_bounds.valuation_ring_structure g} (hs : τ ∈ matrix_quadratic_form_bounds.symm_implies g) (hc : matrix_quadratic_form_bounds.cast_to_complex τ ∈ matrix_quadratic_form_bounds.real_span_lie 𝔥) :
    ∀ x ∈ matrix_quadratic_form_bounds.minimal_sub_object τ, ∀ z ∈ off_diagonal_block 𝔥 τ, (x * z).trace = 0 := by
  intro x hx z hz
  obtain ⟨-, coeff_complex_height_bound, ht⟩ := trace_zero_center_mem_conditions hz
  exact (show x ∈ 𝔥 ∧ (x * z).trace = 0 from
    ((matrix_quadratic_form_bounds.gl_secondary_theorem g).2.2.2.2 τ hs).2 _ (mem_trace_lie_subalgebra hc coeff_complex_height_bound ht) hx).2

theorem scalar_approximation_in_submodule {𝔥 : matrix_quadratic_form_bounds.Lie g} {τ : matrix_quadratic_form_bounds.valuation_ring_structure g} (hA : matrix_quadratic_form_bounds.matrix_bound_from_data.lie_subalgebra_closed_under_commutators 𝔥 τ) {a : matrix_quadratic_form_bounds.real_matrix g ℚ} (ha : a ∈ 𝔥) :
    ∃ n : ℕ, 0 < n ∧ ∃ m ∈ matrix_quadratic_form_bounds.minimal_sub_object τ, (n : ℚ) • a - m ∈ off_diagonal_block 𝔥 τ := by
  have hs := hA.1.1
  have least_value_vanishing := (matrix_quadratic_form_bounds.gl_secondary_theorem g).2.2.2.2 τ hs
  have mem_adjoin_inverse_eval := nilpotent_ideal_membership hs least_value_vanishing.1.2.1 least_value_vanishing.1.2.2
  have h_nonneg_mul := nilpotent_ideal_membership hs hA.1.2.1 hA.1.2.2
  have le := least_value_vanishing.2 𝔥 hA.1.2.2
  obtain ⟨n, hn, m, hm, ho⟩ := decode_list_nat mem_adjoin_inverse_eval a
  refine ⟨n, hn, m, hm, ?_⟩
  set w := (n : ℚ) • a - m with h_wd_eq
  clear_value w
  have hw : w ∈ 𝔥 := by rw [h_wd_eq]; exact sub_mem (𝔥.smul_mem _ ha) (le hm)
  have hcz : ∀ b ∈ 𝔥, w * b = b * w := fun b hb => by
    have hl : w * b - b * w ∈ 𝔥 := by
      have := 𝔥.lie_mem hw hb
      rwa [Ring.lie_def] at this
    refine sub_eq_zero.1 (lie_module_property h_nonneg_mul hl fun c hc => ?_)
    calc ((w * b - b * w) * c).trace = (w * (b * c - c * b)).trace := by
          rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.mul_assoc,
            Matrix.mul_assoc, Matrix.trace_mul_comm b, Matrix.mul_assoc]
      _ = 0 := ho _ (hA.2 b hb c hc)
  have pred_trace : (matrix_quadratic_form_bounds.cast_to_complex τ * matrix_quadratic_form_bounds.toR w).trace = 0 := by
    rw [Matrix.trace_mul_comm]
    exact greedy_orthogonal_outside (matrix_quadratic_form_bounds.minimal_sub_object τ : Set (matrix_quadratic_form_bounds.real_matrix g ℚ)) w ho _ least_value_vanishing.1.2.2
  show w ∈ center_submodule 𝔥 ∧ (matrix_quadratic_form_bounds.cast_to_complex τ * matrix_quadratic_form_bounds.toR w).trace = 0
  exact ⟨Submodule.mem_inf.2 ⟨hw, (show ∀ y ∈ 𝔥, w * y = y * w from hcz)⟩, pred_trace⟩

theorem span_decomposition_intersection {𝔥 : matrix_quadratic_form_bounds.Lie g} {τ : matrix_quadratic_form_bounds.valuation_ring_structure g} (hA : matrix_quadratic_form_bounds.matrix_bound_from_data.lie_subalgebra_closed_under_commutators 𝔥 τ) :
    matrix_quadratic_form_bounds.matrix_bound_from_data.succ_from_bound (matrix_quadratic_form_bounds.minimal_sub_object τ) = (𝔥.toSubmodule : Set (matrix_quadratic_form_bounds.real_matrix g ℚ)) ∩ (pp (off_diagonal_block 𝔥 τ) : Set (matrix_quadratic_form_bounds.real_matrix g ℚ)) := by
  have hs := hA.1.1
  have le := ((matrix_quadratic_form_bounds.gl_secondary_theorem g).2.2.2.2 τ hs).2 𝔥 hA.1.2.2
  have d1 := k_bound_le (𝔥 := 𝔥) hs hA.1.2.2
  have h_nonneg_mul := nilpotent_ideal_membership hs hA.1.2.1 hA.1.2.2
  ext x
  constructor
  · intro hx
    exact ⟨le hx, d1 x hx⟩
  · rintro ⟨hx, hp⟩
    have hx' : x ∈ 𝔥 := hx
    have hp' : ∀ y ∈ off_diagonal_block 𝔥 τ, (x * y).trace = 0 := hp
    obtain ⟨n, hn, m, hm, hw⟩ := scalar_approximation_in_submodule hA hx'
    have wp : ∀ y ∈ off_diagonal_block 𝔥 τ, (((n : ℚ) • x - m) * y).trace = 0 := fun y hy => by
      rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul, hp' y hy,
        d1 m hm y hy, smul_zero, sub_zero]
    have kronecker_delta_index : (n : ℚ) • x - m = 0 := by
      refine lie_module_property h_nonneg_mul (trace_zero_center_mem_conditions hw).1 fun a ha => ?_
      obtain ⟨n', hn', m', hm', hw'⟩ := scalar_approximation_in_submodule hA ha
      have h1 := wp _ hw'
      have h2 : (((n : ℚ) • x - m) * m').trace = 0 := by
        rw [Matrix.trace_mul_comm]; exact d1 m' hm' _ hw
      rw [Matrix.mul_sub, Matrix.trace_sub, h2, sub_zero, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_zero] at h1
      exact h1.resolve_left (by exact_mod_cast hn'.ne')
    have h3 : (n : ℚ) • x ∈ matrix_quadratic_form_bounds.minimal_sub_object τ := by rw [sub_eq_zero.1 kronecker_delta_index]; exact hm
    have := (matrix_quadratic_form_bounds.minimal_sub_object τ).smul_mem ((n : ℚ)⁻¹) h3
    rwa [smul_smul, inv_mul_cancel₀ (by exact_mod_cast hn.ne'), one_smul] at this

end complex_torus_lattice.P.trace_form_and_centralizer

namespace complex_torus_lattice.P
open complex_torus_lattice.P.trace_form_and_centralizer

theorem G_is_well_defined (rel : poly_property_implication) (num : ackermann_growth_bounds_3) : dual_lattice_covering_bound := by
  intro h R X τ 𝔥 hR h4 hA hX
  have hκ : Fintype.card (Fin h ⊕ Fin h) ≤ R := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  obtain ⟨c1, hc1, term_one_x⟩ := bilinear_form_shift_operator.Z.submodule_diophantine_bound_matrix_diophantine_approximation (Fin h ⊕ Fin h) R hR hκ
  obtain ⟨c2, norm_inv_two_complex_le_one, total_scale⟩ := bilinear_form_shift_operator.Z.submodule_operations_diophantine_bound_matrix_diophantine_approximation bilinear_form_shift_operator.valuation_map_eq_val (Fin h ⊕ Fin h) R hR hκ
  have power_difference_bound_unit_norm_integrality : ∀ (k c Y : ℕ), c ≤ approximation_growth_bounds.E k R → ((Y : ℝ) + 2) ^ c ≤ (power_sum_product_bound k R Y : ℝ) := fun k c Y hc => by
    simp only [complex_torus_lattice.power_sum_product_bound, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg Y : (0 : ℝ) ≤ Y)]) hc
  have up : ∀ (a b c Y Z : ℕ), a < c → b < c → Y ≤ power_sum_product_bound b R Z → (power_sum_product_bound a R Y : ℝ) ≤ (power_sum_product_bound c R Z : ℝ) :=
    fun a b c Y Z h1 h2 h3 => by exact_mod_cast num.1 a b c R Y Z hR h1 h2 h3
  have h_power_ge_id : ∀ a Y : ℕ, (Y : ℝ) ≤ (power_sum_product_bound a R Y : ℝ) := fun a Y => by
    exact_mod_cast (num.2.1 a R Y hR).1
  have mono : ∀ (U : Set (matrix_quadratic_form_bounds.real_matrix h ℚ)) (Y Z : ℝ), 0 ≤ Y → Y ≤ Z → bilinear_form_shift_operator.choice_admissibility U Y → bilinear_form_shift_operator.choice_admissibility U Z :=
    fun U Y Z h0 h1 hs => (total_scale Y h0).1 U Z h1 hs
  have hs := hA.1.1
  have h_choice_admissible : bilinear_form_shift_operator.choice_admissibility ((⊥ : Submodule ℚ (matrix_quadratic_form_bounds.real_matrix h ℚ)) : Set (matrix_quadratic_form_bounds.real_matrix h ℚ)) (X : ℝ) := fun x hx => by
    rw [SetLike.mem_coe, Submodule.mem_bot] at hx
    subst hx; exact zero_mem _
  have sh : bilinear_form_shift_operator.choice_admissibility ((𝔥.toSubmodule : Submodule ℚ (matrix_quadratic_form_bounds.real_matrix h ℚ)) : Set (matrix_quadratic_form_bounds.real_matrix h ℚ)) (X : ℝ) := hX
  have choice_admissibility_2 : bilinear_form_shift_operator.choice_admissibility ((mv_poly_zero_coeff 𝔥 : Submodule ℚ (matrix_quadratic_form_bounds.real_matrix h ℚ)) : Set (matrix_quadratic_form_bounds.real_matrix h ℚ)) (power_sum_product_bound 2 R X : ℝ) := by
    rw [centralizer_as_orthogonal_complement]
    exact mono _ _ _ (by positivity) (power_difference_bound_unit_norm_integrality 2 c2 X norm_inv_two_complex_le_one) ((total_scale X (by positivity)).2.2 _ _ sh h_choice_admissible).2.2
  have h_choice_admissibility : bilinear_form_shift_operator.choice_admissibility ((center_submodule 𝔥 : Submodule ℚ (matrix_quadratic_form_bounds.real_matrix h ℚ)) : Set (matrix_quadratic_form_bounds.real_matrix h ℚ)) (power_sum_product_bound 3 R X : ℝ) := by
    have := ((total_scale (power_sum_product_bound 2 R X) (by positivity)).2.2 _ _ (mono _ _ _ (by positivity) (h_power_ge_id 2 X) sh) choice_admissibility_2).2.1
    exact mono _ _ _ (by positivity)
      ((power_difference_bound_unit_norm_integrality 2 c2 _ norm_inv_two_complex_le_one).trans (up 2 2 3 _ X (by norm_num) (by norm_num) le_rfl)) this
  have h_admissibility_2 : bilinear_form_shift_operator.choice_admissibility ((off_diagonal_block 𝔥 τ : Submodule ℚ (matrix_quadratic_form_bounds.real_matrix h ℚ)) : Set (matrix_quadratic_form_bounds.real_matrix h ℚ)) (power_sum_product_bound 6 R X : ℝ) := by
    have := rel h R (power_sum_product_bound 3 R X) τ (center_submodule 𝔥) hR h4 hs (fun z hz => ⟨hA.1.2.1 z (Submodule.mem_inf.1 hz).1,
      independent_family_Z (𝔥 : Set (matrix_quadratic_form_bounds.real_matrix h ℚ)) z (Submodule.mem_inf.1 hz).2 _ hA.1.2.2⟩) h_choice_admissibility
    exact mono _ _ _ (by positivity) (up 5 3 6 _ X (by norm_num) (by norm_num) le_rfl) this
  have h_admissibility : bilinear_form_shift_operator.choice_admissibility ((pp (off_diagonal_block 𝔥 τ) : Submodule ℚ (matrix_quadratic_form_bounds.real_matrix h ℚ)) : Set (matrix_quadratic_form_bounds.real_matrix h ℚ)) (power_sum_product_bound 7 R X : ℝ) := by
    have := (term_one_x (off_diagonal_block 𝔥 τ) (power_sum_product_bound 6 R X) (by positivity) h_admissibility_2).1
    exact mono _ _ _ (by positivity)
      ((power_difference_bound_unit_norm_integrality 1 c1 _ hc1).trans (up 1 6 7 _ X (by norm_num) (by norm_num) le_rfl)) this
  have := ((total_scale (power_sum_product_bound 7 R X) (by positivity)).2.2 _ _ (mono _ _ _ (by positivity) (h_power_ge_id 7 X) sh) h_admissibility).2.1
  rw [span_decomposition_intersection hA]
  exact mono _ _ _ (by positivity)
    ((power_difference_bound_unit_norm_integrality 2 c2 _ norm_inv_two_complex_le_one).trans (up 2 7 9 _ X (by norm_num) (by norm_num) le_rfl)) this

end complex_torus_lattice.P
