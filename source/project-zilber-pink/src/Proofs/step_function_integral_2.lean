module
public import Proofs.vojta_integral_functional
public import Proofs.step_function_distance_2
public import Proofs.step_function_integration_2
public import Proofs.step_projection_volume
public import Proofs.bounded_step_function_props

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace additive_combinatorics_sieve.Field.field_error_bound_existence
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space

namespace integral_finite_sum

theorem integral_to_finite_sum {M : Type*} [valued_complete_lattice M] {x z : step_function_structure_entropy_decomposition_determinant M} {R : ℕ}
    (hx : ∀ a, x.step a = x.step (⌈a⌉ : ℤ)) (hz : ∀ a, z.step a = z.step (⌈a⌉ : ℤ))
    (hxW : x.bounded_support_step R) (h_witness_93 : z.bounded_support_step R) :
    ∫ a, valued_lattice.D1_lt_d (x.step a) (z.step a) =
      ∑ j ∈ Finset.range (2 * R), valued_lattice.D1_lt_d (x.step (R - j)) (z.step (R - j)) := by
  set f : ℝ → ℝ := fun a => valued_lattice.D1_lt_d (x.step a) (z.step a) with hf
  have hint : Integrable f := step_function_convergence.integrable_step_distance x z
  set s : ℕ → Set ℝ := fun j => Set.Ioc ((R : ℝ) - j - 1) (R - j) with hs
  have hdisj : Set.Pairwise (↑(Finset.range (2 * R)) : Set ℕ) (Function.onFun Disjoint s) := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro a ha hb
    simp only [hs, Set.mem_Ioc] at ha hb
    rcases Nat.lt_or_gt_of_ne hij with hl | hl
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hl
      linarith
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast hl
      linarith
  have complex_sign_to_zmod2 : ∀ j, ∫ a in s j, f a = f (R - j) := by
    intro j
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => f (R - j)) (fun a ha => ?_)]
    · simp [Real.volume_real_Ioc]
    · have hc : ⌈a⌉ = (R : ℤ) - j := by
        rw [Int.ceil_eq_iff]
        push_cast
        constructor <;> linarith [ha.1, ha.2]
      simp only [hf]
      rw [hx a, hz a, hc]
      push_cast
      rfl
  have hout : ∀ a ∉ ⋃ j ∈ Finset.range (2 * R), s j, f a = 0 := by
    intro a ha
    by_cases h1 : a ≤ -(R : ℝ)
    · simp only [hf]
      rw [hxW.low a h1, h_witness_93.low a h1, valued_lattice.dist_self_eq_zero_modular_lattice_metric]
    by_cases h2 : (R : ℝ) < a
    · simp only [hf]
      rw [hxW.high a h2, h_witness_93.high a h2, valued_lattice.dist_self_eq_zero_modular_lattice_metric]
    exfalso
    apply ha
    rw [not_le] at h1
    rw [not_lt] at h2
    have hc1 : -(R : ℤ) < ⌈a⌉ := by
      have h3 : ((-(R : ℤ) : ℤ) : ℝ) < (⌈a⌉ : ℝ) := by
        push_cast
        exact lt_of_lt_of_le h1 (Int.le_ceil a)
      exact_mod_cast h3
    have norm_inv_two_complex_le_one : ⌈a⌉ ≤ (R : ℤ) := Int.ceil_le.2 (by exact_mod_cast h2)
    have hn : ((((R : ℤ) - ⌈a⌉).toNat : ℕ) : ℤ) = (R : ℤ) - ⌈a⌉ := Int.toNat_of_nonneg (by omega)
    have ht : ((((R : ℤ) - ⌈a⌉).toNat : ℕ) : ℝ) = (R : ℝ) - (⌈a⌉ : ℝ) := by
      have := congrArg (fun t : ℤ => (t : ℝ)) hn
      push_cast at this
      exact this
    refine Set.mem_iUnion₂.2 ⟨((R : ℤ) - ⌈a⌉).toNat, ?_, ?_⟩
    · simp only [Finset.mem_range]
      omega
    · simp only [hs, Set.mem_Ioc, ht]
      constructor
      · linarith [Int.ceil_lt_add_one a]
      · linarith [Int.le_ceil a]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout,
    integral_biUnion_finset _ (fun _ _ => measurableSet_Ioc) hdisj fun _ _ => hint.integrableOn]
  exact Finset.sum_congr rfl fun j _ => complex_sign_to_zmod2 j

end integral_finite_sum

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

theorem dist_squared_step_bound {k : ℕ} (E : h.matrix_family_structure k) (p : 𝓞 L × 𝓞 L) (q : transcendental_witness L)
    (E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (h.A.res q.1.P).M k) (hE : E.matrix_family_local_compat q E') (hq : (q.1.ι p.1, q.1.ι p.2) ≠ 0) :
    dist (h.field_map q (E.prime_power_vanishing.box_sum_over_finite_set ((p.1 : L), (p.2 : L)))) (E'.prime_power_vanishing.box_sum_over_finite_set (q.1.ι p.1, q.1.ι p.2)) ^ 2 ≤
      4 * E.is_real_vector * ∑ j ∈ Finset.range (2 * E.is_real_vector),
        valued_lattice.D1_lt_d ((h.res q).red ((E.prime_power_vanishing.box_sum_over_finite_set ((p.1 : L), (p.2 : L))).step (E.is_real_vector - j)))
          ((E'.prime_power_vanishing.box_sum_over_finite_set (q.1.ι p.1, q.1.ι p.2)).step (E.is_real_vector - j)) := by
  classical
  have : Infinite L := CharZero.infinite L
  set y := E.prime_power_vanishing.box_sum_over_finite_set ((p.1 : L), (p.2 : L)) with hy
  set z := E'.prime_power_vanishing.box_sum_over_finite_set (q.1.ι p.1, q.1.ι p.2) with hz
  have hp0 : ((p.1 : L), (p.2 : L)) ≠ 0 := by
    intro h0
    apply hq
    have e1 : p.1 = 0 := by simpa using congrArg Prod.fst h0
    have e2 : p.2 = 0 := by simpa using congrArg Prod.snd h0
    simp [e1, e2]
  have h_matrix_eq : E'.is_real_vector = E.is_real_vector := by
    simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.is_real_vector, hE.2.2]
  have hyI : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y E.is_real_vector := matrix_step_filtration_foundations.matrix_step_function_data_structure.bound_at_infinity E.tomatrix_step_function_data_structure hp0
  have hzI : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z E.is_real_vector := by
    rw [← h_matrix_eq]
    exact matrix_step_filtration_foundations.matrix_step_function_data_structure.bound_at_infinity E' hq
  have hxs : ∀ a, (h.field_map q y).step a = (h.res q).red (y.step a) := fun a => by
    simp only [masking_structure.field_map, Field.reduction_data_field_valuation_galois.field_map, step_function_structure_entropy_decomposition_determinant.map_step_eq_apply]
  have hbot : (h.res q).red (⊥ : h.W.M.Sub Unit) = ⊥ := by
    refine (valued_lattice.edist_eq_zero_implies_eq ?_).symm
    rw [valued_lattice.dist_of_le bot_le]
    rw [sub_eq_zero]
    have e := (h.res q).preserves_lattice_configuration_box_element (⊥ : h.W.M.Sub Unit)
    rw [← finite_strict_complete_distance.val_unfold, ← finite_strict_complete_distance.val_unfold] at e
    rw [e]
    simp only [finite_strict_complete_distance.val_unfold, finite_strict_complete_distance.rank_bot_zero]
  have hy_witness := hyI.scaled_component_has
  have h_witness_93 := hzI.scaled_component_has
  have hxW : (h.field_map q y).bounded_support_step E.is_real_vector :=
    ⟨fun a ha => by rw [hxs, hy_witness.low a ha, (h.res q).red_top_is_top_ring_hom_reduction_properties],
      fun a ha => by rw [hxs, hy_witness.high a ha, hbot]⟩
  have hx' : ∀ a, (h.field_map q y).step a = (h.field_map q y).step (⌈a⌉ : ℤ) := fun a => by
    rw [hxs, hxs, ← hyI.1 a]
  obtain ⟨h1, -⟩ := step_function_structure_entropy_decomposition_determinant.distance_bound_by_relative_integral hxW h_witness_93
  rw [← step_function_convergence.integral_step_distance_change_of_variables, integral_finite_sum.integral_to_finite_sum hx' hzI.1 hxW h_witness_93] at h1
  simp only [hxs] at h1
  have hS : 0 ≤ ∑ j ∈ Finset.range (2 * E.is_real_vector),
      valued_lattice.D1_lt_d ((h.res q).red (y.step (E.is_real_vector - j))) (z.step (E.is_real_vector - j)) :=
    Finset.sum_nonneg fun j _ => valued_lattice.dist_nonneg_modular_lattice_metric _ _
  have r_nonneg : (0 : ℝ) ≤ E.is_real_vector := Nat.cast_nonneg _
  calc _ ≤ _ := h1
    _ ≤ _ := by nlinarith

end additive_combinatorics_sieve.Field.field_error_bound_existence
