module

public import Proofs.gaussian_relation_measure
public import Proofs.submodule_relation_properties
import Proofs.nonempty_solution_fiber
import Proofs.unit_lattice_distance
import Proofs.modular_relation_identities
import Proofs.tagged_family_bounds

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.tagged_relation_lattice

variable {C R J : Type}

def tag_map_from_family (p : J → ℝ → C) : Tag (J × ℝ≥0) →o Tag C :=
  ⟨Tag.map fun t => p t.1 t.2, fun _ _ h => ⟨congrArg (fun t : J × ℝ≥0 => p t.1 t.2) h.1, h.2⟩⟩

theorem pair_map_apply (p : J → ℝ → C) (j : J) (y : ℝ≥0) (c : ℝ) :
    tag_map_from_family p ⟨(j, y), c⟩ = ⟨p j y, c⟩ := rfl

theorem pull_pair_eval_simp {r : tagged_rmk C R} (ρ : relation_data_indexed_norm_entropy_fiber r) (pc : J → ℝ → C) (pr : J → ℝ → R) (j₀ j : J)
    (c b : ℝ) :
    (ρ.pull (tag_map_from_family pc) (tag_map_from_family pr)).step_indicator_diff_orthogonal_pair_lattice_steps ⟨(j₀, 0), 0⟩ (fun y => (j, y.toNNReal)) c b =
      ρ.step_indicator_diff_orthogonal_pair_lattice_steps ⟨pr j₀ 0, 0⟩ (pc j) c b := by
  refine ((ρ.pull _ _).glb_characterization_of _ _ c b).unique ?_
  convert ρ.glb_characterization_of ⟨pr j₀ 0, 0⟩ (pc j) c b using 1
  refine Eq.to_iff (congrArg (IsGLB · _) (Set.ext fun A => exists_congr fun y =>
    and_congr_right fun hy => ?_))
  simp [relation_data_indexed_norm_entropy_fiber.pull, pair_map_apply, Real.coe_toNNReal y hy]
  exact Iff.rfl

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def scaled_section_tagged_relation_lattice (ξ : J → E) (j : J) (y : ℝ) : E := y • ξ j

structure well_formed_decomposition_data (r : tagged_rmk C R) (pc : J → ℝ → C) (pr : J → ℝ → R) (c₀ : C) (r₀ : R) (r' : tagged_rmk E E)
    (ξ : J → E) :
    Prop where
  gaussian_space : gaussian_convexity_structure r'
  hc : ∀ j, pc j 0 = c₀
  hr : ∀ j, pr j 0 = r₀
  agree : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (J × ℝ≥0)) (a : ι → Tag (J × ℝ≥0))
    (m : Matrix κ ι ℚ), r.N (tag_map_from_family pr ∘ b) (tag_map_from_family pc ∘ a) m =
      r'.N (tag_map_from_family (scaled_section_tagged_relation_lattice ξ) ∘ b) (tag_map_from_family (scaled_section_tagged_relation_lattice ξ) ∘ a) m

variable {r : tagged_rmk C R} {pc : J → ℝ → C} {pr : J → ℝ → R} {c₀ : C} {r₀ : R} {r' : tagged_rmk E E} {ξ : J → E}

def equivalent_characters (pc : J → ℝ → C) (pr : J → ℝ → R) (ξ : J → E) (j₀ : J) (ρ : relation_data_indexed_norm_entropy_fiber r) (ρ' : relation_data_indexed_norm_entropy_fiber r')
    (A : ρ.Sub Unit) (A' : ρ'.Sub Unit) : Prop :=
  relation_data_indexed_norm_entropy_fiber.submodule_correspondence (ρ.pull (tag_map_from_family pc) (tag_map_from_family pr)) (ρ'.pull (tag_map_from_family (scaled_section_tagged_relation_lattice ξ)) (tag_map_from_family (scaled_section_tagged_relation_lattice ξ)))
    (fun _ : Unit => ⟨(j₀, 0), 0⟩) Unit A A'

namespace well_formed_decomposition_data
variable (h : well_formed_decomposition_data r pc pr c₀ r₀ r' ξ)
include h

theorem kernel_pairing_r0_pc (j j' : J) {y y' : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') (c d : ℝ) :
    r.stab_one ⟨pr j' y', d⟩ ⟨pc j y, c⟩ = Real.exp (c - d + ‖y • ξ j - y' • ξ j'‖ ^ 2 / 2) :=
  (congrArg NNReal.toReal (h.agree (fun _ : Unit => ⟨(j', ⟨y', hy'⟩), d⟩)
    (fun _ : Unit => ⟨(j, ⟨y, hy⟩), c⟩) 1)).trans
    (h.gaussian_space.kernel_pairing_r0_pc (y • ξ j) (y' • ξ j') c d)

theorem kernel_swap_bool_unit (j : J) {y : ℝ} (hy : 0 ≤ y) (β β' : ℝ) :
    r.ones_matrix (fun _ : Unit => ⟨r₀, 0⟩) (fun o : Bool => if o then ⟨pc j y, β⟩ else ⟨c₀, β'⟩) =
      softplus_gaussian_expectation ‖y • ξ j‖ β β' := by
  have e := h.agree (fun _ : Unit => ⟨(j, 0), 0⟩)
    (fun o : Bool => if o then ⟨(j, ⟨y, hy⟩), β⟩ else ⟨(j, 0), β'⟩) fun _ _ => 1
  simp only [Function.comp_def, apply_ite, pair_map_apply, scaled_section_tagged_relation_lattice, NNReal.coe_mk, NNReal.coe_zero,
    zero_smul, h.hc, h.hr] at e
  exact (congrArg NNReal.toReal e).trans (h.gaussian_space.kernel_swap_bool_unit (y • ξ j) β β')

theorem kernel_swap_unit_bool (j : J) {y : ℝ} (hy : 0 ≤ y) (β β' : ℝ) :
    r.ones_matrix (fun o : Bool => if o then ⟨pr j y, -β⟩ else ⟨r₀, -β'⟩) (fun _ : Unit => ⟨c₀, 0⟩) =
      softplus_gaussian_expectation ‖y • ξ j‖ β β' := by
  have e := h.agree (fun o : Bool => if o then ⟨(j, ⟨y, hy⟩), -β⟩ else ⟨(j, 0), -β'⟩)
    (fun _ : Unit => ⟨(j, 0), 0⟩) fun _ _ => 1
  simp only [Function.comp_def, apply_ite, pair_map_apply, scaled_section_tagged_relation_lattice, NNReal.coe_mk, NNReal.coe_zero,
    zero_smul, h.hc, h.hr] at e
  exact (congrArg NNReal.toReal e).trans (h.gaussian_space.kernel_swap_unit_bool (y • ξ j) β β')

variable (j₀ : J) (ρ : relation_data_indexed_norm_entropy_fiber r) (ρ' : relation_data_indexed_norm_entropy_fiber r')

theorem rel_scaled_via_approx {j₀ : J} {ρ : relation_data_indexed_norm_entropy_fiber r} {ρ' : relation_data_indexed_norm_entropy_fiber r'} {A B : ρ.Sub Unit} {A' B' : ρ'.Sub Unit}
    (hA : equivalent_characters pc pr ξ j₀ ρ ρ' A A') (hB : equivalent_characters pc pr ξ j₀ ρ ρ' B B') :
    ρ.M.rel A B = ρ'.M.rel A' B' := by
  simpa [relation_data_indexed_norm_entropy_fiber.pull] using (relation_data_indexed_norm_entropy_fiber.submodule_correspondence.rel_scaled_via_approx (c := 1)
    (fun b a m => (h.agree b a m).symm.trans (one_mul _).symm) hA hB).symm

private theorem compat_high_low_meet {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Tag (J × ℝ≥0))
    (b : κ → Tag (J × ℝ≥0)) :
    equivalent_characters pc pr ξ j₀ ρ ρ' (ρ.high (tag_map_from_family pc ∘ a) ⊓ ρ.low (tag_map_from_family pr ∘ b) ⊔ ρ.K ⟨r₀, 0⟩)
      (ρ'.high (tag_map_from_family (scaled_section_tagged_relation_lattice ξ) ∘ a) ⊓ ρ'.low (tag_map_from_family (scaled_section_tagged_relation_lattice ξ) ∘ b) ⊔ ρ'.K ⟨0, 0⟩) := by
  rw [show ρ.K ⟨r₀, 0⟩ = (ρ.pull (tag_map_from_family pc) (tag_map_from_family pr)).low fun _ : Unit => ⟨(j₀, 0), 0⟩ by
      simp [submodule_lattice_relation.low_of_unit_eq_K, relation_data_indexed_norm_entropy_fiber.pull, pair_map_apply, h.hr],
    show ρ'.K ⟨0, 0⟩ = (ρ'.pull (tag_map_from_family (scaled_section_tagged_relation_lattice ξ)) (tag_map_from_family (scaled_section_tagged_relation_lattice ξ))).low
      fun _ : Unit => ⟨(j₀, 0), 0⟩ by
      simp [submodule_lattice_relation.low_of_unit_eq_K, relation_data_indexed_norm_entropy_fiber.pull, pair_map_apply, scaled_section_tagged_relation_lattice]]
  exact lattice_distance_bracketing.rel_preserves_high_low_composite _ _ _ a b

theorem compat_K_base : equivalent_characters pc pr ξ j₀ ρ ρ' (ρ.K ⟨r₀, 0⟩) (ρ'.K ⟨0, 0⟩) := by
  simpa [relation_data_indexed_norm_entropy_fiber.high, relation_data_indexed_norm_entropy_fiber.low] using
    h.compat_high_low_meet j₀ ρ ρ' Empty.elim Empty.elim

theorem compat_U_join_K (j : J) {y : ℝ} (hy : 0 ≤ y) (c : ℝ) :
    equivalent_characters pc pr ξ j₀ ρ ρ' (ρ.U ⟨pc j y, c⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ'.U ⟨y • ξ j, c⟩ ⊔ ρ'.K ⟨0, 0⟩) := by
  have e := h.compat_high_low_meet j₀ ρ ρ' (fun _ : Unit => ⟨(j, ⟨y, hy⟩), c⟩)
    Empty.elim
  simp [relation_data_indexed_norm_entropy_fiber.high, relation_data_indexed_norm_entropy_fiber.low] at e
  exact e

theorem compat_U_meet_K_join (j : J) {y : ℝ} (hy : 0 ≤ y) (c d : ℝ) :
    equivalent_characters pc pr ξ j₀ ρ ρ' (ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨pr j y, d⟩ ⊔ ρ.K ⟨r₀, 0⟩)
      (ρ'.U ⟨0, c⟩ ⊓ ρ'.K ⟨y • ξ j, d⟩ ⊔ ρ'.K ⟨0, 0⟩) := by
  have e := h.compat_high_low_meet j₀ ρ ρ' (fun _ : Unit => ⟨(j, 0), c⟩)
    (fun _ : Unit => ⟨(j, ⟨y, hy⟩), d⟩)
  simp [relation_data_indexed_norm_entropy_fiber.high, relation_data_indexed_norm_entropy_fiber.low] at e
  nth_rw 1 [← h.hc j, ← zero_smul ℝ (ξ j)]
  exact e

theorem step_indicator_diff_relation_bound (j : J) (c b : ℝ) :
    equivalent_characters pc pr ξ j₀ ρ ρ' (ρ.step_indicator_diff_orthogonal_pair_lattice_steps ⟨r₀, 0⟩ (pc j) c b) (ρ'.color_indicator (ξ j) b ⟨0, c⟩) := by
  have e := relation_data_indexed_norm_entropy_fiber.compatibility_of_under_morphism (ρ.pull (tag_map_from_family pc) (tag_map_from_family pr))
    (ρ'.pull (tag_map_from_family (scaled_section_tagged_relation_lattice ξ)) (tag_map_from_family (scaled_section_tagged_relation_lattice ξ))) ⟨(j₀, 0), 0⟩ (fun y => (j, y.toNNReal))
    c b
  rw [pull_pair_eval_simp, pull_pair_eval_simp, h.hr] at e
  have ball_bounded_prop : upper_set 0 (ξ j) = scaled_section_tagged_relation_lattice ξ j := funext fun y => zero_add _
  simpa [equivalent_characters, scaled_section_tagged_relation_lattice, relation_data_indexed_norm_entropy_fiber.color_indicator, ball_bounded_prop] using e

theorem sup_relation_bound {α : Type} (B : Finset α) {A : α → ρ.Sub Unit} {A' : α → ρ'.Sub Unit}
    (hA : ∀ b, equivalent_characters pc pr ξ j₀ ρ ρ' (A b) (A' b)) :
    equivalent_characters pc pr ξ j₀ ρ ρ' (B.sup A ⊔ ρ.K ⟨r₀, 0⟩) (B.sup A' ⊔ ρ'.K ⟨0, 0⟩) := by
  induction B using Finset.cons_induction with
  | empty => simpa using h.compat_K_base j₀ ρ ρ'
  | cons b B _ ih =>
    simp only [Finset.sup_cons, sup_assoc]
    exact relation_data_indexed_norm_entropy_fiber.submodule_correspondence.sup (hA b) ih

theorem measure_rel_pc_base (j : J) (c b : ℝ) : ρ.M.rel (ρ.step_indicator_diff_orthogonal_pair_lattice_steps ⟨r₀, 0⟩ (pc j) c b) (ρ.K ⟨r₀, 0⟩) =
    ENNReal.ofReal (Real.exp c * gaussian_tail_probability_indexed_norm_entropy_fiber ‖ξ j‖ b) := by
  obtain ⟨ρ'⟩ := r'.nonempty_solution_set_indexed_norm_entropy_fiber
  rw [h.rel_scaled_via_approx (h.step_indicator_diff_relation_bound j ρ ρ' j c b) (h.compat_K_base j ρ ρ'), h.gaussian_space.rho_rel_exp_scaling,
    h.gaussian_space.rel_single_vector, ENNReal.ofReal_mul (Real.exp_pos c).le]

theorem measure_rel_infimum_two_pc (j j' : J) {p q s : ℝ} (hp : p ^ 2 = ‖ξ j‖ ^ 2)
    (hq : p * q = inner ℝ (ξ j) (ξ j'))
    (hs : q ^ 2 + s ^ 2 = ‖ξ j'‖ ^ 2) (a b : ℝ) :
    ρ.M.rel (ρ.step_indicator_diff_orthogonal_pair_lattice_steps ⟨r₀, 0⟩ (pc j) 0 a ⊓ ρ.step_indicator_diff_orthogonal_pair_lattice_steps ⟨r₀, 0⟩ (pc j') 0 b) (ρ.K ⟨r₀, 0⟩) =
      ENNReal.ofReal (bivariate_gaussian_probability p q s a b) := by
  obtain ⟨ρ'⟩ := r'.nonempty_solution_set_indexed_norm_entropy_fiber
  exact (h.rel_scaled_via_approx (relation_data_indexed_norm_entropy_fiber.submodule_correspondence.inf (h.step_indicator_diff_relation_bound j ρ ρ' j 0 a) (h.step_indicator_diff_relation_bound j ρ ρ' j' 0 b))
    (h.compat_K_base j ρ ρ')).trans (h.gaussian_space.rel_two_vectors_infimum ρ' _ _ hp hq hs a b)

theorem approximation_pc_finite_sup (j : J) {y : ℝ} (hy : 0 < y) (c : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ B : Finset ℝ,
    ρ.M.rel (ρ.U ⟨pc j y, c⟩) ((B.sup fun b => ρ.step_indicator_diff_orthogonal_pair_lattice_steps ⟨r₀, 0⟩ (pc j) (c + y * b) b) ⊔ ρ.K ⟨r₀, 0⟩)
      ≤ ε := by
  obtain ⟨ρ'⟩ := r'.nonempty_solution_set_indexed_norm_entropy_fiber
  obtain ⟨B, hB⟩ := h.gaussian_space.rho_finite_cover_bound ρ' (y • ξ j) c hε
  have e : ((fun b => ρ'.color_indicator (ξ j) b ⟨0, c + y * b⟩) ∘ (· / y)) =
      fun b => ρ'.color_indicator (y • ξ j) b ⟨0, c + b⟩ := funext fun b => by
    rw [Function.comp_apply, mul_div_cancel₀ b hy.ne', ← gaussian_measure_step_approximation.scalar_mult_homogeneity ρ' (ξ j) hy,
      mul_div_cancel₀ b hy.ne']
  refine ⟨B.image (· / y), (ρ.M.rel_monotone_left le_sup_left _).trans ((h.rel_scaled_via_approx
    (h.compat_U_join_K j ρ ρ' j hy.le c) (h.sup_relation_bound j ρ ρ' (B.image (· / y))
    fun b => h.step_indicator_diff_relation_bound j ρ ρ' j (c + y * b) b)).le.trans ?_)⟩
  rw [Finset.sup_image, e]
  exact (gaussian_measure_step_approximation.rel_subadditive _ _ _).trans
    (by rwa [ρ'.M.rel_zero_of_le le_sup_right, add_zero])

theorem limsup_measure_convergence (j : J) (c : ℝ) {b b' : ℝ} (hb : b < b') :
    ρ.M.corner_distance_structure atTop (fun y : ℝ => ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨pr j y, -(y * b')⟩ ⊔ ρ.K ⟨r₀, 0⟩)
      fun _ => ρ.step_indicator_diff_orthogonal_pair_lattice_steps ⟨r₀, 0⟩ (pc j) c b := by
  obtain ⟨ρ'⟩ := r'.nonempty_solution_set_indexed_norm_entropy_fiber
  refine .rel_tendsto_zero_imp_converges (h.gaussian_space.rho_tendsto_zero ρ' (ξ j) c hb) ?_
  filter_upwards [eventually_ge_atTop 0] with y hy
  exact (h.rel_scaled_via_approx (h.compat_U_meet_K_join j ρ ρ' j hy c _) (h.step_indicator_diff_relation_bound j ρ ρ' j c b)).le.trans
    ((gaussian_measure_step_approximation.rel_subadditive _ _ _).trans
      (by rw [ρ'.M.rel_zero_of_le (gaussian_measure_step_approximation.lower_bound_K ρ' _ _ _), add_zero]))

end well_formed_decomposition_data
end entropy_decomposition_determinant.indexed_norm_entropy_fiber.tagged_relation_lattice
