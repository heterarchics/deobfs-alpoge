module

public import Proofs.gaussian_softplus_expectation
public import Proofs.submodule_rel_tendsto
import Proofs.norm_entropy_fiber_nonempty
import Proofs.lattice_distance_bracketing
import Proofs.subobject_lattice_measure

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.tagged_relation_lattice

variable {C R J : Type}

def tag_map_from_family (p : J → ℝ → C) : Tag (J × ℝ≥0) →o Tag C :=
  ⟨Tag.map fun t => p t.1 t.2, fun _ _ h => ⟨congrArg (fun t : J × ℝ≥0 => p t.1 t.2) h.1, h.2⟩⟩

theorem tag_map_from_family_apply (p : J → ℝ → C) (j : J) (y : ℝ≥0) (c : ℝ) : tag_map_from_family p ⟨(j, y), c⟩ = ⟨p j y, c⟩ := rfl

private theorem low_eq_K [Preorder C] [Preorder R] {r : norm_structure_indexed_norm_entropy_fiber C R} (ρ : relation_data_indexed_norm_entropy_fiber r) (k : R) :
    ρ.low (fun _ : Unit => k) = ρ.K k := by simp [relation_data_indexed_norm_entropy_fiber.low]

theorem pull_at_origin {r : finite_gen_and_algebraic_trivial C R} (ρ : relation_data_indexed_norm_entropy_fiber r) (pc : J → ℝ → C) (pr : J → ℝ → R) (j₀ j : J) (c b : ℝ) :
    (ρ.pull (tag_map_from_family pc) (tag_map_from_family pr)).step_indicator_diff_orthogonal_pair_lattice_steps ⟨(j₀, 0), 0⟩ (fun y => (j, y.toNNReal)) c b =
      ρ.step_indicator_diff_orthogonal_pair_lattice_steps ⟨pr j₀ 0, 0⟩ (pc j) c b := by
  have existence_good_model : {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨pc j y, c - y * b⟩ ⊔ ρ.K ⟨pr j₀ 0, 0⟩} =
      {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨pc j y.toNNReal, c - y * b⟩ ⊔ ρ.K ⟨pr j₀ 0, 0⟩} :=
    Set.ext fun A => exists_congr fun y => and_congr_right fun hy => by rw [Real.coe_toNNReal y hy]
  have neighborhood_property_conclusion := ρ.is_glb_fiber_count_bounds ⟨pr j₀ 0, 0⟩ (pc j) c b
  rw [existence_good_model] at neighborhood_property_conclusion
  exact (relation_data_indexed_norm_entropy_fiber.is_glb_fiber_count_bounds _ _ _ _ _).unique neighborhood_property_conclusion

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def scaled_section_tagged_relation_lattice (ξ : J → E) (j : J) (y : ℝ) : E := y • ξ j

structure refined_local_solution_data (r : finite_gen_and_algebraic_trivial C R) (pc : J → ℝ → C) (pr : J → ℝ → R) (c₀ : C) (r₀ : R) (r' : finite_gen_and_algebraic_trivial E E) (ξ : J → E) :
    Prop where
  gaussian_space : gaussian_space_structure r'
  hc : ∀ j, pc j 0 = c₀
  hr : ∀ j, pr j 0 = r₀
  agree : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (J × ℝ≥0)) (a : ι → Tag (J × ℝ≥0))
    (m : Matrix κ ι ℚ), r.N (tag_map_from_family pr ∘ b) (tag_map_from_family pc ∘ a) m =
      r'.N (tag_map_from_family (scaled_section_tagged_relation_lattice ξ) ∘ b) (tag_map_from_family (scaled_section_tagged_relation_lattice ξ) ∘ a) m

variable {r : finite_gen_and_algebraic_trivial C R} {pc : J → ℝ → C} {pr : J → ℝ → R} {c₀ : C} {r₀ : R} {r' : finite_gen_and_algebraic_trivial E E} {ξ : J → E}

def equiv_valuation_padic_valuation_properties (pc : J → ℝ → C) (pr : J → ℝ → R) (ξ : J → E) (j₀ : J) (ρ : relation_data_indexed_norm_entropy_fiber r) (ρ' : relation_data_indexed_norm_entropy_fiber r')
    (A : ρ.Sub Unit) (A' : ρ'.Sub Unit) : Prop :=
  relation_data_indexed_norm_entropy_fiber.relation_structure (ρ.pull (tag_map_from_family pc) (tag_map_from_family pr)) (ρ'.pull (tag_map_from_family (scaled_section_tagged_relation_lattice ξ)) (tag_map_from_family (scaled_section_tagged_relation_lattice ξ)))
    (fun _ : Unit => ⟨(j₀, 0), 0⟩) Unit A A'

namespace refined_local_solution_data
variable (h : refined_local_solution_data r pc pr c₀ r₀ r' ξ)
include h

theorem exp_formula (j j' : J) {y y' : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') (c d : ℝ) :
    r.one_2 ⟨pr j' y', d⟩ ⟨pc j y, c⟩ = Real.exp (c - d + ‖y • ξ j - y' • ξ j'‖ ^ 2 / 2) :=
  (congrArg NNReal.toReal
    (h.agree (fun _ : Unit => ⟨(j', .mk y' hy'), d⟩) (fun _ : Unit => ⟨(j, .mk y hy), c⟩) 1)).trans
    (h.gaussian_space.exp_formula _ _ c d)

theorem forward_formula (j : J) {y : ℝ} (hy : 0 ≤ y) (β β' : ℝ) :
    r.ones_matrix (fun _ : Unit => ⟨r₀, 0⟩) (fun o : Bool => if o then ⟨pc j y, β⟩ else ⟨c₀, β'⟩) =
      softplus_gaussian_expectation ‖y • ξ j‖ β β' := by
  have := h.agree (fun _ : Unit => ⟨(j, 0), 0⟩)
    (fun o : Bool => if o then ⟨(j, .mk y hy), β⟩ else ⟨(j, 0), β'⟩) fun _ _ => 1
  simp only [Function.comp_def, apply_ite (tag_map_from_family _), tag_map_from_family_apply, scaled_section_tagged_relation_lattice, NNReal.coe_zero, zero_smul, h.hc, h.hr,
    NNReal.coe_mk] at this
  exact (congrArg NNReal.toReal this).trans (h.gaussian_space.forward_formula _ β β')

theorem reverse_formula (j : J) {y : ℝ} (hy : 0 ≤ y) (β β' : ℝ) :
    r.ones_matrix (fun o : Bool => if o then ⟨pr j y, -β⟩ else ⟨r₀, -β'⟩) (fun _ : Unit => ⟨c₀, 0⟩) =
      softplus_gaussian_expectation ‖y • ξ j‖ β β' := by
  have := h.agree (fun o : Bool => if o then ⟨(j, .mk y hy), -β⟩ else ⟨(j, 0), -β'⟩)
    (fun _ : Unit => ⟨(j, 0), 0⟩) fun _ _ => 1
  simp only [Function.comp_def, apply_ite (tag_map_from_family _), tag_map_from_family_apply, scaled_section_tagged_relation_lattice, NNReal.coe_zero, zero_smul, h.hc, h.hr,
    NNReal.coe_mk] at this
  exact (congrArg NNReal.toReal this).trans (h.gaussian_space.reverse_formula _ β β')

variable (j₀ : J) (ρ : relation_data_indexed_norm_entropy_fiber r) (ρ' : relation_data_indexed_norm_entropy_fiber r')

theorem rel_scaled_via_approx {j₀ : J} {ρ : relation_data_indexed_norm_entropy_fiber r} {ρ' : relation_data_indexed_norm_entropy_fiber r'} {A B : ρ.Sub Unit} {A' B' : ρ'.Sub Unit}
    (hA : equiv_valuation_padic_valuation_properties pc pr ξ j₀ ρ ρ' A A') (hB : equiv_valuation_padic_valuation_properties pc pr ξ j₀ ρ ρ' B B') : ρ.M.rel A B = ρ'.M.rel A' B' := by
  have := relation_data_indexed_norm_entropy_fiber.relation_structure.rel_scaled_via_approx (c := 1) (fun b a m => (h.agree b a m).symm.trans (one_mul _).symm) hA hB
  rw [ENNReal.coe_one, one_mul] at this
  exact this.symm

private theorem rel_high_low_meets_K {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Tag (J × ℝ≥0)) (b : κ → Tag (J × ℝ≥0)) :
    equiv_valuation_padic_valuation_properties pc pr ξ j₀ ρ ρ' (ρ.high (tag_map_from_family pc ∘ a) ⊓ ρ.low (tag_map_from_family pr ∘ b) ⊔ ρ.K ⟨r₀, 0⟩)
      (ρ'.high (tag_map_from_family (scaled_section_tagged_relation_lattice ξ) ∘ a) ⊓ ρ'.low (tag_map_from_family (scaled_section_tagged_relation_lattice ξ) ∘ b) ⊔ ρ'.K ⟨0, 0⟩) := by
  have word := lattice_distance_bracketing.relation_preservation_under_construction (ρ.pull (tag_map_from_family pc) (tag_map_from_family pr)) (ρ'.pull (tag_map_from_family (scaled_section_tagged_relation_lattice ξ)) (tag_map_from_family (scaled_section_tagged_relation_lattice ξ)))
    (fun _ : Unit => ⟨(j₀, 0), 0⟩) a b
  rw [low_eq_K, low_eq_K] at word
  rw [← h.hr j₀, ← zero_smul ℝ (ξ j₀)]
  exact word

theorem rel_K_base_case : equiv_valuation_padic_valuation_properties pc pr ξ j₀ ρ ρ' (ρ.K ⟨r₀, 0⟩) (ρ'.K ⟨0, 0⟩) := by
  simpa [relation_data_indexed_norm_entropy_fiber.high] using h.rel_high_low_meets_K j₀ ρ ρ' (Empty.elim : Empty → _) (Empty.elim : Empty → _)

theorem rel_U_meets_K (j : J) {y : ℝ} (hy : 0 ≤ y) (c : ℝ) :
    equiv_valuation_padic_valuation_properties pc pr ξ j₀ ρ ρ' (ρ.U ⟨pc j y, c⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ'.U ⟨y • ξ j, c⟩ ⊔ ρ'.K ⟨0, 0⟩) := by
  simpa [relation_data_indexed_norm_entropy_fiber.high, relation_data_indexed_norm_entropy_fiber.low, tag_map_from_family_apply, scaled_section_tagged_relation_lattice] using
    h.rel_high_low_meets_K j₀ ρ ρ' (fun _ : Unit => ⟨(j, .mk y hy), c⟩) (Empty.elim : Empty → _)

theorem rel_U_meets_K_meets_K (j : J) {y : ℝ} (hy : 0 ≤ y) (c d : ℝ) :
    equiv_valuation_padic_valuation_properties pc pr ξ j₀ ρ ρ' (ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨pr j y, d⟩ ⊔ ρ.K ⟨r₀, 0⟩)
      (ρ'.U ⟨0, c⟩ ⊓ ρ'.K ⟨y • ξ j, d⟩ ⊔ ρ'.K ⟨0, 0⟩) := by
  simpa [relation_data_indexed_norm_entropy_fiber.high, relation_data_indexed_norm_entropy_fiber.low, tag_map_from_family_apply, scaled_section_tagged_relation_lattice, h.hc] using
    h.rel_high_low_meets_K j₀ ρ ρ' (fun _ : Unit => ⟨(j, 0), c⟩) fun _ : Unit => ⟨(j, .mk y hy), d⟩

theorem rel_to (j : J) (c b : ℝ) :
    equiv_valuation_padic_valuation_properties pc pr ξ j₀ ρ ρ' (ρ.step_indicator_diff_orthogonal_pair_lattice_steps ⟨r₀, 0⟩ (pc j) c b) (ρ'.index_var (ξ j) b ⟨0, c⟩) := by
  have cut := (ρ.pull (tag_map_from_family pc) (tag_map_from_family pr)).rel_eq_2 (ρ'.pull (tag_map_from_family (scaled_section_tagged_relation_lattice ξ)) (tag_map_from_family (scaled_section_tagged_relation_lattice ξ)))
    ⟨(j₀, 0), 0⟩ (fun y => (j, y.toNNReal)) c b
  have e : scaled_section_tagged_relation_lattice ξ j = upper_set 0 (ξ j) := funext fun y => (zero_add _).symm
  rwa [pull_at_origin, pull_at_origin, h.hr, e, scaled_section_tagged_relation_lattice, zero_smul] at cut

theorem rel_finset_sup_meets_K {α : Type} (B : Finset α) {A : α → ρ.Sub Unit} {A' : α → ρ'.Sub Unit}
    (hA : ∀ b, equiv_valuation_padic_valuation_properties pc pr ξ j₀ ρ ρ' (A b) (A' b)) :
    equiv_valuation_padic_valuation_properties pc pr ξ j₀ ρ ρ' (B.sup A ⊔ ρ.K ⟨r₀, 0⟩) (B.sup A' ⊔ ρ'.K ⟨0, 0⟩) := by
  induction B using Finset.cons_induction with
  | empty => simpa only [sup_empty, bot_sup_eq] using h.rel_K_base_case j₀ ρ ρ'
  | cons b B _ ih =>
    rw [sup_cons, sup_cons, sup_assoc, sup_assoc]
    exact relation_data_indexed_norm_entropy_fiber.relation_structure.sup (hA b) ih

theorem rel_measure_single (j : J) (c b : ℝ) : ρ.M.rel (ρ.step_indicator_diff_orthogonal_pair_lattice_steps ⟨r₀, 0⟩ (pc j) c b) (ρ.K ⟨r₀, 0⟩) =
    ENNReal.ofReal (Real.exp c * gaussian_tail_probability_indexed_norm_entropy_fiber ‖ξ j‖ b) := by
  obtain ⟨ρ'⟩ := r'.nonempty_indexed_norm_entropy_fiber
  rw [h.rel_scaled_via_approx (h.rel_to j ρ ρ' j c b) (h.rel_K_base_case j ρ ρ'), h.gaussian_space.rho_rel_exp_scaling, h.gaussian_space.rel_measure_single_element,
    ENNReal.ofReal_mul (Real.exp_pos c).le]

theorem rel_measure_two_index_intersection (j j' : J) {p q s : ℝ} (hp : p ^ 2 = ‖ξ j‖ ^ 2) (hq : p * q = inner ℝ (ξ j) (ξ j'))
    (hs : q ^ 2 + s ^ 2 = ‖ξ j'‖ ^ 2) (a b : ℝ) :
    ρ.M.rel (ρ.step_indicator_diff_orthogonal_pair_lattice_steps ⟨r₀, 0⟩ (pc j) 0 a ⊓ ρ.step_indicator_diff_orthogonal_pair_lattice_steps ⟨r₀, 0⟩ (pc j') 0 b) (ρ.K ⟨r₀, 0⟩) =
      ENNReal.ofReal (bivariate_gaussian_probability p q s a b) := by
  obtain ⟨ρ'⟩ := r'.nonempty_indexed_norm_entropy_fiber
  exact (h.rel_scaled_via_approx (relation_data_indexed_norm_entropy_fiber.relation_structure.inf (h.rel_to j ρ ρ' j 0 a) (h.rel_to j ρ ρ' j' 0 b)) (h.rel_K_base_case j ρ ρ')).trans
    (h.gaussian_space.rel_measure_two_element_gram_schmidt ρ' _ _ hp hq hs a b)

theorem rel_U_covered_by_small_measure (j : J) {y : ℝ} (hy : 0 < y) (c : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ B : Finset ℝ,
    ρ.M.rel (ρ.U ⟨pc j y, c⟩) ((B.sup fun b => ρ.step_indicator_diff_orthogonal_pair_lattice_steps ⟨r₀, 0⟩ (pc j) (c + y * b) b) ⊔ ρ.K ⟨r₀, 0⟩) ≤ ε := by
  obtain ⟨ρ'⟩ := r'.nonempty_indexed_norm_entropy_fiber
  obtain ⟨B, hB⟩ := h.gaussian_space.rho_finite_cover_bound ρ' (y • ξ j) c hε
  refine ⟨B.image (· / y), (ρ.M.rel_mono_left_modular_lattice_metric_2 (le_sup_left (b := ρ.K ⟨r₀, 0⟩)) _).trans ?_⟩
  rw [h.rel_scaled_via_approx (h.rel_U_meets_K j ρ ρ' j hy.le c) (h.rel_finset_sup_meets_K j ρ ρ' _ fun b => h.rel_to j ρ ρ' j (c + y * b) b),
    sup_image]
  refine (gaussian_measure_step_approximation.rel_join_le_add _ _ _).trans ?_
  rw [ρ'.M.rel_eq_zero_of_le_modular_lattice_metric le_sup_right, add_zero]
  convert hB using 4
  funext b
  rw [Function.comp_apply, ← gaussian_measure_step_approximation.gaussian_integral_scale_invariant ρ' (ξ j) hy, mul_div_cancel₀ b hy.ne']

theorem rel_limit_of_U_meets_K (j : J) (c : ℝ) {b b' : ℝ} (hb : b < b') :
    ρ.M.witt_congruence_pair atTop (fun y : ℝ => ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨pr j y, -(y * b')⟩ ⊔ ρ.K ⟨r₀, 0⟩)
      fun _ => ρ.step_indicator_diff_orthogonal_pair_lattice_steps ⟨r₀, 0⟩ (pc j) c b := by
  obtain ⟨ρ'⟩ := r'.nonempty_indexed_norm_entropy_fiber
  have of_target := distance_structure_entropy_decomposition_determinant.witt_congruence_pair.val_sup_cubic_bound (h.gaussian_space.rho_tendsto_zero ρ' (ξ j) c hb)
    (.Le_antitone (.of_forall fun _ => gaussian_measure_step_approximation.lower_bound_gaussian_measure_step_approximation ρ' (ξ j) b ⟨0, c⟩))
  refine of_target.congr' ((eventually_ge_atTop 0).mono fun y hy => ?_)
  exact (h.rel_scaled_via_approx (h.rel_U_meets_K_meets_K j ρ ρ' j hy c _) (h.rel_to j ρ ρ' j c b)).symm

end refined_local_solution_data
end entropy_decomposition_determinant.indexed_norm_entropy_fiber.tagged_relation_lattice
