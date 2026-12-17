module

public import Proofs.action_distance_zmod_shift
public import Proofs.conditional_projection_equiv
public import Proofs.diophantine_approx_matrices
public import Proofs.modular_approximation_bounds
public import Proofs.convolution_measurable_entropy
public import Proofs.step_function_energy
public import Proofs.scalar_matrix_commute
import Proofs.projection_orth_decomp
import Proofs.uniform_random_var_equiv
import Proofs.independent_family_props
import Proofs.renaming_agreement_properties
import Proofs.projection_norm_lipschitz
import Proofs.equidistribution_relabeling
import Proofs.ball_truncation_lattice
import Proofs.dual_span_decomposition
import Proofs.probabilistic_independence_bounds_4
import Proofs.kernel_equivariance_local
import Proofs.admissible_group_action
import Proofs.joint_measure_shifts
import Proofs.step_function_integration
public import Proofs.zero_structured_element

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

namespace matrix_word_data


section step_function_structure_matrix_step_filtration_foundations

def matrix_from_fin3 (a : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -a; 0, 1]

theorem shear_matrix_det_one (a : ℤ) : (matrix_from_fin3 a).det = 1 := by
  simp [matrix_from_fin3, Matrix.det_fin_two]

theorem shear_rows_pairwise_independent {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) :
    Pairwise fun v v' => matrix_from_fin3 (ν v) 0 0 * matrix_from_fin3 (ν v') 0 1 - matrix_from_fin3 (ν v) 0 1 * matrix_from_fin3 (ν v') 0 0 ≠ 0 := by
  intro v v' h
  have h' := hν.ne h
  simp [matrix_from_fin3]
  omega

def good_point_condition_predicate_height_bounds {k : ℕ} (ν : Fin k → ℤ) (pt : ℤ × ℤ) : Prop :=
  Int.gcd pt.1 pt.2 = 1 ∧ ∀ v, pt.1 - ν v * pt.2 ≠ 0

variable {Γ : Type} [Fintype Γ] {k : ℕ}

def construct_approximating_family {ν : Fin k → ℤ} (hν : Function.Injective ν) (t : ℝ≥0) (R : ℕ) (z : Fin k → approximation_data_field_sieve_construction w Γ)
    (X : product_finite_type → Γ) : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M k :=
  build_diophantine_approx_data (fun v => matrix_from_fin3 (ν v)) (fun v => shear_matrix_det_one (ν v)) (shear_rows_pairwise_independent hν)
    (fun v => matrix_step_filtration_foundations.trunc_id_of_bounded R (t • (z v).Y X)) R (fun v => matrix_step_filtration_foundations.trunc_satisfies_bound R _)

def scaled_equidistributed_point {ν : Fin k → ℤ} (hν : Function.Injective ν) (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ)
    (z : Fin k → approximation_data_field_sieve_construction w Γ) (X : product_finite_type → Γ) : w.A.M.F :=
  ((k : ℝ≥0) * t)⁻¹ • ((construct_approximating_family hν t R z X).mk_step_function_data.support_pair ((pt.1 : ℚ), (pt.2 : ℚ))).is_rat_of

theorem scaled_point_is_equidistributed {ν : Fin k → ℤ} (hν : Function.Injective ν) (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ)
    (z : Fin k → approximation_data_field_sieve_construction w Γ) : Eqv (scaled_equidistributed_point hν pt t R z) := by
  intro g X hX
  have h : ∀ v, t • (z v).Y (loc_action g X) = g • (t • (z v).Y X) := fun v => by
    rw [← (z v).eqv g X hX]
    exact (smul_comm g t _).symm
  simp only [scaled_equidistributed_point, construct_approximating_family]
  rw [smul_comm g, binomial_matrix_interpolation_properties.scalar_commutes_with_construction]
  simp only [h]

theorem scaled_point_mean_zero {ν : Fin k → ℤ} (hν : Function.Injective ν) (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ)
    (z : Fin k → approximation_data_field_sieve_construction w Γ) (X : product_finite_type → Γ) (hX : uniform_random_variable X) : (scaled_equidistributed_point hν pt t R z X).step_mean = 0 := by
  simp only [scaled_equidistributed_point]
  rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, step_function_structure_entropy_decomposition_determinant.step_function_component_is_zero (submodule_index_one w.A), mul_zero]

theorem scaled_point_satisfies_fix {ν : Fin k → ℤ} (hν : Function.Injective ν) (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ)
    (z : Fin k → approximation_data_field_sieve_construction w Γ) (X : product_finite_type → Γ) (hX : uniform_random_variable X) : stabilizer_of_coloring X (scaled_equidistributed_point hν pt t R z X) :=
  (scaled_point_is_equidistributed hν pt t R z).span_implies hX

def to_multilinear_map {ν : Fin k → ℤ} (hν : Function.Injective ν) (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ)
    (z : Fin k → approximation_data_field_sieve_construction w Γ) : approximation_data_field_sieve_construction w Γ where
  Y := scaled_equidistributed_point hν pt t R z
  eqv := scaled_point_is_equidistributed hν pt t R z
  mean := scaled_point_mean_zero hν pt t R z
  fix := scaled_point_satisfies_fix hν pt t R z

end step_function_structure_matrix_step_filtration_foundations

section section_name_5

variable {Γ Θ tiling_type : Type} [Fintype Γ] [Fintype Θ] [Fintype tiling_type]

def single_step (ρ : ℝ≥0) (φ : Γ → Θ) (ψ : Γ → tiling_type) (y : approximation_data_field_sieve_construction w Γ) : approximation_data_field_sieve_construction w Γ :=
  scale_tower ρ (perturbed_element_construction ρ ψ (perturbed_element_construction ρ φ y))

end section_name_5

section valuation_subring_residue_field

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (q' α)]

theorem swap_pair_eqv_forward :
    uniform_fiber_cardinality fun a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => zmod_shift_add a.1 a.2 := by
  intro c
  have e : {a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) // zmod_shift_add a.1 a.2 = c} ≃ (∀ α, ZMod (q' α)) :=
    { toFun := fun a => a.1.2
      invFun := fun d => ⟨(fun α => c α - ((d α).val : ZMod (q α)), d), by
        funext α; simp only [zmod_shift_add]; ring⟩
      left_inv := fun a => by
        obtain ⟨⟨x, d⟩, h⟩ := a
        apply Subtype.ext
        simp only [Prod.mk.injEq, and_true]
        funext α
        have h' := congrFun h α
        simp only [zmod_shift_add] at h'
        rw [← h']
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

theorem swap_pair_eqv_reverse :
    uniform_fiber_cardinality fun a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => zmod_shift_add a.2 a.1 := by
  intro c
  have e : {a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) // zmod_shift_add a.2 a.1 = c} ≃ (∀ α, ZMod (q' α)) :=
    { toFun := fun a => a.1.1
      invFun := fun d => ⟨(d, fun α => c α - ((d α).val : ZMod (q α))), by
        funext α; simp only [zmod_shift_add]; ring⟩
      left_inv := fun a => by
        obtain ⟨⟨d, x⟩, h⟩ := a
        apply Subtype.ext
        simp only [Prod.mk.injEq, true_and]
        funext α
        have h' := congrFun h α
        simp only [zmod_shift_add] at h'
        rw [← h']
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]

theorem product_eqv_q_qprime (θ : ℝ≥0) (y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))) :
    Eqv fun V : product_finite_type → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) =>
      y.Y (fun o => zmod_shift_add (V o).1 (V o).2) ⊞₂ θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => (V o).2 := by
  intro g V hV
  have hu : uniform_random_variable fun o => zmod_shift_add (V o).1 (V o).2 := hV.comp swap_pair_eqv_forward
  have hL : Loc fun o => (V o).2 := hV.1.comp Prod.snd
  simp only
  rw [smul_add_distributive, smul_comm, W_equivariance g hL, y.eqv g _ hu]
  rfl

theorem product_mean_zero_q_qprime (θ : ℝ≥0) (y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α)))
    (V : product_finite_type → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) (hV : uniform_random_variable V) :
    (y.Y (fun o => zmod_shift_add (V o).1 (V o).2) ⊞₂ θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => (V o).2).step_mean = 0 := by
  have hu : uniform_random_variable fun o => zmod_shift_add (V o).1 (V o).2 := hV.comp swap_pair_eqv_forward
  have hL : Loc fun o => (V o).2 := hV.1.comp Prod.snd
  rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, y.mean _ hu, tow_mean_of_local_zero _ hL, mul_zero, add_zero]

theorem product_fix_q_qprime (θ : ℝ≥0) (y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α)))
    (V : product_finite_type → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) (hV : uniform_random_variable V) :
    stabilizer_of_coloring V (y.Y (fun o => zmod_shift_add (V o).1 (V o).2) ⊞₂ θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => (V o).2) := by
  have hu : uniform_random_variable fun o => zmod_shift_add (V o).1 (V o).2 := hV.comp swap_pair_eqv_forward
  have hL : Loc fun o => (V o).2 := hV.1.comp Prod.snd
  have h₁ : stabilizer_of_coloring V (y.Y fun o => zmod_shift_add (V o).1 (V o).2) :=
    (y.fix _ hu).mono fun ω ω' h => by simp only [h]
  have h₂ : stabilizer_of_coloring V (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => (V o).2) :=
    (W_Z_satisfies_predicate hL).mono fun ω ω' h => congrArg Prod.snd h
  intro g hg
  rw [smul_add_distributive, smul_comm, h₁ g hg, h₂ g hg]

def product_structure_q_qprime (θ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] (y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))) :
    approximation_data_field_sieve_construction w ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) where
  Y V := y.Y (fun o => zmod_shift_add (V o).1 (V o).2) ⊞₂ θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => (V o).2
  eqv := product_eqv_q_qprime θ y
  mean := product_mean_zero_q_qprime θ y
  fix := product_fix_q_qprime θ y

def push_product_fst_snd (θ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] (y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))) :
    approximation_data_field_sieve_construction w (∀ α, ZMod (q α)) :=
  push (single_step 2 Prod.fst Prod.snd (product_structure_q_qprime θ q' y))

theorem product_eqv_qprime_q (ρ : ℝ≥0) (y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))) :
    Eqv fun V : product_finite_type → (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) =>
      y.Y (fun o => zmod_shift_add (V o).2 (V o).1) ⊞₂ ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => (V o).2 := by
  intro g V hV
  have hu : uniform_random_variable fun o => zmod_shift_add (V o).2 (V o).1 := hV.comp swap_pair_eqv_reverse
  have hL : Loc fun o => (V o).2 := hV.1.comp Prod.snd
  simp only
  rw [smul_add_distributive, smul_comm, W_equivariance g hL, y.eqv g _ hu]
  rfl

theorem product_mean_zero_qprime_q (ρ : ℝ≥0) (y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α)))
    (V : product_finite_type → (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (hV : uniform_random_variable V) :
    (y.Y (fun o => zmod_shift_add (V o).2 (V o).1) ⊞₂ ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => (V o).2).step_mean = 0 := by
  have hu : uniform_random_variable fun o => zmod_shift_add (V o).2 (V o).1 := hV.comp swap_pair_eqv_reverse
  have hL : Loc fun o => (V o).2 := hV.1.comp Prod.snd
  rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, y.mean _ hu, tow_mean_of_local_zero _ hL, mul_zero, add_zero]

theorem product_fix_qprime_q (ρ : ℝ≥0) (y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α)))
    (V : product_finite_type → (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (hV : uniform_random_variable V) :
    stabilizer_of_coloring V (y.Y (fun o => zmod_shift_add (V o).2 (V o).1) ⊞₂ ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => (V o).2) := by
  have hu : uniform_random_variable fun o => zmod_shift_add (V o).2 (V o).1 := hV.comp swap_pair_eqv_reverse
  have hL : Loc fun o => (V o).2 := hV.1.comp Prod.snd
  have h₁ : stabilizer_of_coloring V (y.Y fun o => zmod_shift_add (V o).2 (V o).1) :=
    (y.fix _ hu).mono fun ω ω' h => by simp only [h]
  have h₂ : stabilizer_of_coloring V (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => (V o).2) :=
    (W_Z_satisfies_predicate hL).mono fun ω ω' h => congrArg Prod.snd h
  intro g hg
  rw [smul_add_distributive, smul_comm, h₁ g hg, h₂ g hg]

def product_structure_qprime_q (ρ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] (y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))) :
    approximation_data_field_sieve_construction w ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) where
  Y V := y.Y (fun o => zmod_shift_add (V o).2 (V o).1) ⊞₂ ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => (V o).2
  eqv := product_eqv_qprime_q ρ y
  mean := product_mean_zero_qprime_q ρ y
  fix := product_fix_qprime_q ρ y

def injective_reindex (ρ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] (y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))) :
    approximation_data_field_sieve_construction w (∀ α, ZMod (q' α)) :=
  push (product_structure_qprime_q ρ q' y)

end valuation_subring_residue_field

section Relations

variable {Γ : Type} [Fintype Γ]

def corner_distance_structure (y y' : approximation_data_field_sieve_construction w Γ) (e : ℝ) : Prop := ∀ X : product_finite_type → Γ, uniform_random_variable X → dist (y.Y X) (y'.Y X) ≤ e

def shift_invariance_bounds (y : approximation_data_field_sieve_construction w Γ) (R D o : ℝ) : Prop := ∀ X : product_finite_type → Γ, uniform_random_variable X → w.approximation_sequence (y.Y X) R D o

def approximable_by_ball (y : approximation_data_field_sieve_construction w Γ) (R o : ℝ) : Prop :=
  ∀ X : product_finite_type → Γ, uniform_random_variable X → ∃ u : w.A.M.F, step_function_threshold_probabilistic_independence_bounds u R ∧ dist u (y.Y X) ≤ o

def valuation_ordering_property (y : approximation_data_field_sieve_construction w Γ) (S Λ e : ℝ) : Prop :=
  ∀ X X' : product_finite_type → Γ, uniform_random_variable X → uniform_random_variable X' → ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 → probability_x (fun o => X o ≠ X' o) ≤ τ →
    dist (y.Y X) (y.Y X') ≤ e + Λ * sqrt_three_tau_power_plus_tau_h τ S

end Relations


section Laws

variable {Γ Γ' Φ : Type} [Fintype Γ] [Fintype Γ'] [Fintype Φ]

theorem equiv_is_valid (e : Γ' ≃ Γ) : uniform_fiber_cardinality e := by
  intro c
  have h1 : Nat.card {a // e a = c} = 1 := by
    rw [Nat.card_eq_one_iff_exists]
    exact ⟨⟨e.symm c, e.apply_symm_apply c⟩, fun x =>
      Subtype.ext ((e.symm_apply_apply x.1).symm.trans (congrArg e.symm x.2))⟩
  rw [h1, one_mul, Fintype.card_congr e]

theorem prod_snd_is_valid : uniform_fiber_cardinality (Prod.snd : Φ × Γ → Γ) := by
  intro c
  have e : {a : Φ × Γ // a.2 = c} ≃ Φ :=
    { toFun := fun a => a.1.1
      invFun := fun x => ⟨(x, c), rfl⟩
      left_inv := fun a => by obtain ⟨⟨x, y⟩, h⟩ := a; simp only at h; subst h; rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]

theorem prod_fst_is_valid : uniform_fiber_cardinality (Prod.fst : Γ × Φ → Γ) := by
  intro c
  have e : {a : Γ × Φ // a.1 = c} ≃ Φ :=
    { toFun := fun a => a.1.2
      invFun := fun x => ⟨(c, x), rfl⟩
      left_inv := fun a => by obtain ⟨⟨x, y⟩, h⟩ := a; simp only at h; subst h; rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

theorem push_y_evaluates_component (y : approximation_data_field_sieve_construction w (Γ × Φ)) (X : product_finite_type → Γ) (U : product_finite_type → Φ) (h : uniform_random_variable (shifted_pair X U)) :
    (push y).Y X = preserves_truncation X (y.Y (shifted_pair X U)) :=
  pushforward_map_eq y X U h

theorem y_image_constant (y : approximation_data_field_sieve_construction w Γ) (X X' : product_finite_type → Γ) (hX : uniform_random_variable X) (hX' : uniform_random_variable X') :
    norm_from_origin (y.Y X) = norm_from_origin (y.Y X') := by
  obtain ⟨g, hg⟩ := iterated_step.equimeasurable_implies_relabeling hX hX'
  rw [← hg, ← y.eqv g X hX]
  have hip : inner_product_form (g • y.Y X) (g • y.Y X) = inner_product_form (y.Y X) (y.Y X) := smul_preserves_distance g _ _
  have hsq : ∀ x : w.A.M.F, inner_product_form x x = norm_from_origin x ^ 2 := fun x => by
    simp only [inner_product_form, dist_self]; ring
  rw [hsq, hsq] at hip
  exact ((pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 hip).symm

open Classical in
def y_common_value (y : approximation_data_field_sieve_construction w Γ) : ℝ := if h : ∃ X : product_finite_type → Γ, uniform_random_variable X then norm_from_origin (y.Y h.choose) else 0

theorem y_common_value_witness (y : approximation_data_field_sieve_construction w Γ) (X : product_finite_type → Γ) (hX : uniform_random_variable X) : y_common_value y = norm_from_origin (y.Y X) := by
  have hex : ∃ X : product_finite_type → Γ, uniform_random_variable X := ⟨X, hX⟩
  rw [y_common_value, dif_pos hex]
  exact y_image_constant y _ _ hex.choose_spec hX

end Laws

end matrix_word_data

end spectral_character_approximation
