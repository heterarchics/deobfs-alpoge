module

public import Proofs.witt_vector_shift
public import Proofs.asymptotic_relation_properties

@[expose] public section

noncomputable section
namespace spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant spectral_character_approximation.witt_vector_p_adic_framework
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds)

namespace ghost_map_reduce_witt_coefficients
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem ghost_map_linear_combination (g : transfer_structure_congruence p m) (v : witt_vector_finsupp p) :
    witt_vector_group_action g v = Finsupp.linearCombination (witt_vector_over_Zp p) (fun l => finsupp_zmod_to_witt_vector_map (g.1 (single_finsupp_probabilistic_independence_bounds l))) v :=
  (Finsupp.linearCombination_apply _ _).symm

theorem ghost_map_coefficient_vanishing (g : transfer_structure_congruence p m) (v : witt_vector_finsupp p) (i : ℕ)
    (h : ∀ l, v l ≠ 0 → g.1 (single_finsupp_probabilistic_independence_bounds l) i = 0) : witt_vector_group_action g v i = 0 := by
  unfold witt_vector_group_action
  rw [Finsupp.sum_apply]
  refine Finset.sum_eq_zero fun l hl => ?_
  simp [finsupp_zmod_to_witt_vector_map, h l (Finsupp.mem_support_iff.1 hl)]

omit [Fact p.Prime] in
theorem hyperspace_zeroth_coefficient_vanishes {a : finsupp_zmod_p_pow p m} (ha : a ∈ module_map_teichmuller.hyp (1 : transfer_structure_congruence p m) 0) : a 0 = 0 := by
  have hle : module_map_teichmuller.hyp (1 : transfer_structure_congruence p m) 0 ≤ LinearMap.ker (Finsupp.lapply 0) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, hk, rfl⟩
    change (Finsupp.single k (1 : ZMod (p ^ (m + 1)))) 0 = 0
    rw [Finsupp.single_apply]
    exact ite_eq_right_iff.2 fun h => absurd h (Set.mem_compl_singleton_iff.1 hk)
  simpa using hle ha

def zmod_to_witt_ring_hom (p m : ℕ) [Fact p.Prime] : ZMod (p ^ (m + 1)) →+* algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p :=
  ZMod.castHom (dvd_pow_self p m.succ_ne_zero) (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)

def witte_vector_constant_coeff : witt_vector_finsupp p →+ (ℕ →₀ algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) :=
  Finsupp.mapRange.addMonoidHom (WittVector.constantCoeff (p := p) (R := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)).toAddMonoidHom

def reduce (g : transfer_structure_congruence p m) : (ℕ →₀ algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) →ₗ[algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p] (ℕ →₀ algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) :=
  Finsupp.linearCombination (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) fun l => (g.1 (single_finsupp_probabilistic_independence_bounds l)).mapRange (zmod_to_witt_ring_hom p m) (map_zero _)

theorem constant_coeff_of_teichmuller_lift (x : ZMod (p ^ (m + 1))) :
    WittVector.constantCoeff ((x.val : witt_vector_over_Zp p)) = zmod_to_witt_ring_hom p m x := by
  rw [map_natCast, zmod_to_witt_ring_hom, ZMod.castHom_apply, ZMod.natCast_val]

theorem constant_coeff_smul_teichmuller (x : witt_vector_over_Zp p) (a : finsupp_zmod_p_pow p m) :
    witte_vector_constant_coeff (x • finsupp_zmod_to_witt_vector_map a) = WittVector.constantCoeff x • a.mapRange (zmod_to_witt_ring_hom p m) (map_zero _) := by
  ext i
  show WittVector.constantCoeff (x * ((a i).val : witt_vector_over_Zp p)) = WittVector.constantCoeff x * zmod_to_witt_ring_hom p m (a i)
  rw [map_mul, constant_coeff_of_teichmuller_lift]

theorem ghost_map_commutes_with_reduce (g : transfer_structure_congruence p m) (v : witt_vector_finsupp p) : witte_vector_constant_coeff (witt_vector_group_action g v) = reduce g (witte_vector_constant_coeff v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp [ghost_map_linear_combination]
  | add v w boolean_component_weight hw =>
    rw [ghost_map_linear_combination, map_add, ← ghost_map_linear_combination,
      ← ghost_map_linear_combination, map_add, boolean_component_weight, hw, map_add, map_add]
  | single l x =>
    rw [witt_vector_group_action, Finsupp.sum_single_index (by rw [zero_smul]), constant_coeff_smul_teichmuller]
    simp [witte_vector_constant_coeff, reduce, Finsupp.linearCombination_single]

theorem reduce_commutes_with_map_range (g : transfer_structure_congruence p m) (a : finsupp_zmod_p_pow p m) :
    reduce g (a.mapRange (zmod_to_witt_ring_hom p m) (map_zero _)) = (g.1 a).mapRange (zmod_to_witt_ring_hom p m) (map_zero _) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [Finsupp.mapRange_add (map_add _), map_add, ha, hb]
  | single l r =>
    have sieve_exists : (Finsupp.single l r : finsupp_zmod_p_pow p m) = r • single_finsupp_probabilistic_independence_bounds l := by simp
    rw [Finsupp.mapRange_single, reduce, Finsupp.linearCombination_single, sieve_exists, map_smul]
    ext i
    simp

theorem reduce_injective_ghost_map_reduce_witt_coefficients (g : transfer_structure_congruence p m) : Function.Injective (reduce g) := by
  have hinv : (reduce g⁻¹).comp (reduce g) = LinearMap.id := by
    refine Finsupp.lhom_ext fun l b => ?_
    have h_rk_apply : (g⁻¹).1 (g.1 (single_finsupp_probabilistic_independence_bounds l)) = single_finsupp_probabilistic_independence_bounds l := by
      rw [← LinearEquiv.mul_apply, ← Subgroup.coe_mul, inv_mul_cancel]
      rfl
    have sieve_exists : reduce g (Finsupp.single l b) = b • (g.1 (single_finsupp_probabilistic_independence_bounds l)).mapRange (zmod_to_witt_ring_hom p m) (map_zero _) :=
      Finsupp.linearCombination_single _ _ _
    rw [LinearMap.comp_apply, sieve_exists, map_smul, reduce_commutes_with_map_range, h_rk_apply, Finsupp.mapRange_single, map_one, Finsupp.smul_single_one, LinearMap.id_apply]
  exact Function.LeftInverse.injective (g := reduce g⁻¹) fun w => LinearMap.congr_fun hinv w

theorem is_unit_iff_constant_coeff_ne_zero (x : witt_vector_over_Zp p) : IsUnit x ↔ WittVector.constantCoeff x ≠ 0 :=
  ⟨fun h => (h.map _).ne_zero, fun h => WittVector.isUnit_of_coeff_zero_ne_zero x (by simpa using h)⟩

theorem reduce_preserves_property (g : transfer_structure_congruence p m) {v : witt_vector_finsupp p} (boolean_component_weight : v.witt_vector_is_unit_coeff) : (witt_vector_group_action g v).witt_vector_is_unit_coeff := by
  obtain ⟨l, hl⟩ := boolean_component_weight
  have kernel_nonzero_2 : witte_vector_constant_coeff v ≠ 0 := fun h =>
    (is_unit_iff_constant_coeff_ne_zero _).1 hl (by simpa [witte_vector_constant_coeff] using DFunLike.congr_fun h l)
  have hne' : witte_vector_constant_coeff (witt_vector_group_action g v) ≠ 0 := by
    rw [ghost_map_commutes_with_reduce]
    exact fun h => kernel_nonzero_2 (reduce_injective_ghost_map_reduce_witt_coefficients g (h.trans (map_zero _).symm))
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hne'
  exact ⟨i, (is_unit_iff_constant_coeff_ne_zero _).2 (by simpa [witte_vector_constant_coeff] using hi)⟩

end ghost_map_reduce_witt_coefficients

open ghost_map_reduce_witt_coefficients in
theorem witt_vector_operator_preserves_vanishing_and_scaling : ghost_map_reduce_witt_coefficients := by
  intro p _ m g v i cons_le_sum_pairs _ alg_hom_result boolean_component_weight
  refine ⟨ghost_map_coefficient_vanishing g v 0 fun l hl => ?_, reduce_preserves_property g boolean_component_weight,
    ghost_map_coefficient_vanishing g v i, fun c => ?_⟩
  · have h_last_bound_3 : l ≠ 0 := by
      rintro rfl
      exact hl cons_le_sum_pairs
    have hmem : single_finsupp_probabilistic_independence_bounds l ∈ module_map_teichmuller.hyp (1 : transfer_structure_congruence p m) 0 := Submodule.subset_span ⟨l, h_last_bound_3, rfl⟩
    refine hyperspace_zeroth_coefficient_vanishes ?_
    rw [← alg_hom_result]
    exact Submodule.mem_map_of_mem hmem
  · simp only [ghost_map_linear_combination, map_smul]

end spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.main_theorems_and_valuation_conditions
