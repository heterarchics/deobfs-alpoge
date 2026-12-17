module

public import Proofs.coupling_measure_entropy_2
import Proofs.integral_convergence_telescoping

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace entropy_decomposition_determinant.iterative_join_energy
open shift_admissible_point shifted_valued_lattice valued_lattice
variable {L : Type*} [Lattice L] [shifted_valued_lattice L] (F G H : shift_admissible_point L)

def stab_sup_pi (β γ : ℝ) : shift_admissible_point L := (F.shift β).combine_x (G.shift γ)
def term (τ s : ℝ) : shift_admissible_point L := stab_sup_pi F G (τ * s) (-(1 - τ) * s)
def iterative_join (τ a δ : ℝ) : ℕ → shift_admissible_point L
  | 0 => term F G τ a
  | k + 1 => (iterative_join τ a δ k).sup_2 (term F G τ (a + (k + 1) * δ))
def step_indicator_diff_orthogonal_pair_lattice_steps (s : ℝ) : ℝ := ((F.shift s).combine_x G).atom_2
def energy_functional (τ s : ℝ) : ℝ :=
  dist H ((F.shift s).combine_x G) ^ 2 - 2 * (1 - τ) * (s * step_indicator_diff_orthogonal_pair_lattice_steps F G s - ∫ r in (0:ℝ)..s, step_indicator_diff_orthogonal_pair_lattice_steps F G r)

theorem shifted_join_point_eq (β γ : ℝ) : (stab_sup_pi F G β γ).pt = shifted_valued_lattice.shift β F.pt ⊓ shifted_valued_lattice.shift γ G.pt := rfl

theorem shifted_join_decomposition (β γ : ℝ) : stab_sup_pi F G β γ = ((F.shift (β - γ)).combine_x G).shift γ :=
  shift_admissible_point.ext (by simp only [shifted_join_point_eq, shift_pt_simp, inf_pair_pt, OrderIso.map_inf, ← shift_add, add_sub_cancel])

theorem shifted_join_distance_sq (β γ : ℝ) : dist H (stab_sup_pi F G β γ) ^ 2 = dist H ((F.shift (β - γ)).combine_x G) ^ 2 +
    2 * γ * (step_indicator_diff_orthogonal_pair_lattice_steps F G (β - γ) - H.atom_2) + γ ^ 2 * rank L := by
  rw [shifted_join_decomposition, dist_comm, dist_shift_formula, dist_comm, step_indicator_diff_orthogonal_pair_lattice_steps]

theorem term_distance_sq (τ s : ℝ) : dist H (term F G τ s) ^ 2 = dist H ((F.shift s).combine_x G) ^ 2 -
    2 * (1 - τ) * s * (step_indicator_diff_orthogonal_pair_lattice_steps F G s - H.atom_2) + ((1 - τ) * s) ^ 2 * rank L := by
  rw [term, shifted_join_distance_sq, show τ * s - -(1 - τ) * s = s by ring]; ring

theorem step_indicator_diff_as_Ioc_indicators (s : ℝ) : step_indicator_diff_orthogonal_pair_lattice_steps F G s = G.atom_2 - cross_rel G F s := by
  simp only [step_indicator_diff_orthogonal_pair_lattice_steps, atom_2, cross_rel, rel, inf_pair_pt, shift_pt_simp, inf_comm G.pt, sub_sub_cancel]

theorem shifted_join_symmetry (r : ℝ) : (F.shift (-r)).combine_x G = ((G.shift r).combine_x F).shift (-r) :=
  shift_admissible_point.ext (by simp only [shift_pt_simp, inf_pair_pt, OrderIso.map_inf, shift_neg_inverse, inf_comm])

theorem support_function_negation (r : ℝ) : step_indicator_diff_orthogonal_pair_lattice_steps F G (-r) = step_indicator_diff_orthogonal_pair_lattice_steps G F r - r * rank L := by
  rw [step_indicator_diff_orthogonal_pair_lattice_steps, shifted_join_symmetry, shift_weight_add, step_indicator_diff_orthogonal_pair_lattice_steps]; ring

theorem support_function_monotone_iterative_join_energy : Monotone (step_indicator_diff_orthogonal_pair_lattice_steps F G) := fun _ _ h => val_monotone_modular_lattice_metric_2 (inf_le_inf_right _ (F.shift_point_monotone h))

theorem support_function_continuous : Continuous (step_indicator_diff_orthogonal_pair_lattice_steps F G) := continuous_coupling_measure_entropy.comp (inf_pair_continuous F G)

theorem energy_functional_continuous (τ : ℝ) : Continuous (energy_functional F G H τ) := by
  have h₁ := inf_pair_continuous F G
  have h₂ := support_function_continuous F G
  have h₃ : Continuous fun s => ∫ r in (0:ℝ)..s, step_indicator_diff_orthogonal_pair_lattice_steps F G r :=
    continuous_iff_continuousAt.2 fun s => (h₂.integral_hasStrictDerivAt 0 s).hasDerivAt.continuousAt
  unfold energy_functional
  fun_prop

theorem continuous_squared_distance_to_H (τ : ℝ) : Continuous fun s => dist H (term F G τ s) ^ 2 := by
  have h₁ := inf_pair_continuous F G
  have h₂ := support_function_continuous F G
  simp only [term_distance_sq]
  fun_prop

variable {τ : ℝ} (hτ : τ ∈ Icc (0:ℝ) 1)

theorem iterative_point_le_sup (τ a δ : ℝ) {j k : ℕ} (h : j ≤ k) : (term F G τ (a + j * δ)).pt ≤ (iterative_join F G τ a δ k).pt := by
  induction k, h using Nat.le_induction with
  | base =>
    rcases j with _ | j
    · simp [iterative_join]
    · rw [Nat.cast_succ]; exact le_sup_right
  | succ k _ ih => exact ih.trans le_sup_left

theorem step_function_exp_bound {τ a δ : ℝ} {k : ℕ} {x : L} (h : ∀ j ≤ k, (term F G τ (a + j * δ)).pt ≤ x) :
    (iterative_join F G τ a δ k).pt ≤ x := by
  induction k with
  | zero => simpa [iterative_join] using h 0 le_rfl
  | succ k ih => exact sup_le (ih fun j hj => h j (hj.trans k.le_succ)) (by simpa using h (k + 1) le_rfl)

include hτ

theorem iterative_step_unfold (a : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) :
    (iterative_join F G τ a δ k).combine_x (term F G τ (a + (k + 1) * δ)) =
      stab_sup_pi F G (τ * (a + k * δ)) (-(1 - τ) * (a + (k + 1) * δ)) := by
  have upper : (iterative_join F G τ a δ k).pt ≤ shifted_valued_lattice.shift (τ * (a + k * δ)) F.pt := step_function_exp_bound F G fun j hj =>
    inf_le_left.trans (F.shift_point_monotone (by have := hτ.1; gcongr))
  refine shift_admissible_point.ext (le_antisymm (inf_le_inf upper inf_le_right)
    (le_inf (le_trans ?_ (iterative_point_le_sup F G τ a δ le_rfl)) ?_))
  · exact inf_le_inf_left _ (G.shift_point_monotone (by nlinarith [mul_nonneg (sub_nonneg.2 hτ.2) hδ]))
  · exact inf_le_inf_right _ (F.shift_point_monotone (by nlinarith [mul_nonneg hτ.1 hδ]))

theorem chain_antitone (s : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) : dist H (term F G τ s) ^ 2 -
    dist H (stab_sup_pi F G (τ * (s - δ)) (-(1 - τ) * s)) ^ 2 ≤ energy_functional F G H τ s - energy_functional F G H τ (s - τ * δ) := by
  have t₀ : 0 ≤ τ * δ := mul_nonneg hτ.1 hδ
  have int := fun a b => (support_function_monotone_iterative_join_energy F G).intervalIntegrable (μ := volume) (a := a) (b := b)
  have low : ∫ _ in (s - τ * δ)..s, step_indicator_diff_orthogonal_pair_lattice_steps F G (s - τ * δ) ≤ ∫ r in (s - τ * δ)..s, step_indicator_diff_orthogonal_pair_lattice_steps F G r :=
    intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const (int ..) fun r hr => support_function_monotone_iterative_join_energy F G hr.1
  rw [intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul,
    ← intervalIntegral.integral_interval_sub_left (int 0 s) (int 0 _)] at low
  rw [term_distance_sq, shifted_join_distance_sq, show τ * (s - δ) - -(1 - τ) * s = s - τ * δ by ring, energy_functional, energy_functional]
  nlinarith [mul_le_mul_of_nonneg_left low (sub_nonneg.2 hτ.2)]

theorem iterative_squared_distance_telescoping_bound (a : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) :
    dist H (iterative_join F G τ a δ k) ^ 2 ≤ dist H (term F G τ a) ^ 2 +
      ∑ j ∈ Finset.range k, (energy_functional F G H τ (a + (j + 1) * δ) - energy_functional F G H τ (a + (j + 1) * δ - τ * δ)) := by
  induction k with
  | zero => simp [iterative_join]
  | succ k ih =>
    have sub := parallelogram_inequality_coupling_measure_entropy H (iterative_join F G τ a δ k) (term F G τ (a + (k + 1) * δ))
    have step := chain_antitone F G H hτ (a + (k + 1) * δ) hδ
    rw [show a + (k + 1) * δ - δ = a + k * δ by ring] at step
    rw [iterative_step_unfold F G hτ a hδ] at sub
    rw [Finset.sum_range_succ, iterative_join]
    linarith

theorem lipschitz_bound_term (s t : ℝ) : rel (term F G τ s).pt (term F G τ t).pt ≤ |s - t| * rank L := by
  have h₁ := (rel_mono_left_modular_lattice_metric_2 (inf_le_left : (term F G τ s).pt ≤ _) _).trans (shift_lipschitz F (τ * s) (τ * t))
  have h₂ := (rel_mono_left_modular_lattice_metric_2 (inf_le_right : (term F G τ s).pt ≤ _) _).trans
    (shift_lipschitz G (-(1 - τ) * s) (-(1 - τ) * t))
  rw [← mul_sub, abs_mul, abs_of_nonneg hτ.1] at h₁
  rw [← mul_sub, abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.2 hτ.2)] at h₂
  exact (rel_meet_inequality ..).trans ((add_le_add h₁ h₂).trans_eq (by ring))

omit hτ

theorem symmetric_distance_integral_identity (τ c : ℝ) : dist H (term F G τ (-c)) ^ 2 + τ * (energy_functional F G H τ c - energy_functional F G H τ (-c)) =
    (1 - τ) * dist H ((G.shift c).combine_x F) ^ 2 + τ * dist H ((F.shift c).combine_x G) ^ 2 - τ * (1 - τ) *
      (2 * (((∫ r in (0:ℝ)..c, cross_rel F G r) - c * cross_rel F G c) + ((∫ r in (0:ℝ)..c, cross_rel G F r) - c * cross_rel G F c))) := by
  have right : ∀ F G : shift_admissible_point L, ∫ r in (0:ℝ)..c, step_indicator_diff_orthogonal_pair_lattice_steps F G r = c * G.atom_2 - ∫ r in (0:ℝ)..c, cross_rel G F r := fun F G => by
    simp only [step_indicator_diff_as_Ioc_indicators]
    rw [intervalIntegral.integral_sub intervalIntegrable_const (pair_function_antitone G F).intervalIntegrable]
    simp
  have left : ∫ r in (0:ℝ)..(-c), step_indicator_diff_orthogonal_pair_lattice_steps F G r = c ^ 2 / 2 * rank L - ∫ r in (0:ℝ)..c, step_indicator_diff_orthogonal_pair_lattice_steps G F r := by
    have flip := intervalIntegral.integral_comp_neg (a := 0) (b := c) (step_indicator_diff_orthogonal_pair_lattice_steps F G)
    simp only [support_function_negation] at flip
    rw [intervalIntegral.integral_sub (support_function_monotone_iterative_join_energy G F).intervalIntegrable
      ((continuous_mul_const (rank L)).intervalIntegrable ..), intervalIntegral.integral_mul_const,
      integral_id, neg_zero, intervalIntegral.integral_symm 0 (-c)] at flip
    linarith
  have tail_span : dist H ((F.shift (-c)).combine_x G) ^ 2 =
      dist H ((G.shift c).combine_x F) ^ 2 - 2 * c * (step_indicator_diff_orthogonal_pair_lattice_steps G F c - H.atom_2) + c ^ 2 * rank L := by
    rw [shifted_join_symmetry, dist_comm, dist_shift_formula, dist_comm, step_indicator_diff_orthogonal_pair_lattice_steps]; ring
  rw [term_distance_sq, energy_functional, energy_functional, tail_span, left, right, right, support_function_negation, step_indicator_diff_as_Ioc_indicators, step_indicator_diff_as_Ioc_indicators]
  ring

theorem bound_tendsto_continuity (τ : ℝ) :
    Tendsto (fun c => dist H (term F G τ (-c)) ^ 2 + τ * (energy_functional F G H τ c - energy_functional F G H τ (-c))) atTop
      (𝓝 ((1 - τ) * dist H F ^ 2 + τ * dist H G ^ 2 - τ * (1 - τ) * dist F G ^ 2)) := by
  have tail := fun F G : shift_admissible_point L => integral_minus_boundary_tends_to_total (pair_function_antitone F G) (distance_nonneg_orthogonal_pair_lattice_steps F G) (integrable_on_positive_reals_of_pair_function F G)
  have of_target := fun F G : shift_admissible_point L => (tendsto_const_nhds (x := H).dist (inf_pair_tendsto_at_top F G)).pow 2
  simp only [symmetric_distance_integral_identity]
  rw [rep_distance_squared F G, integral_add (integrable_on_positive_reals_of_pair_function F G) (integrable_on_positive_reals_of_pair_function G F)]
  exact (((of_target G F).const_mul _).add ((of_target F G).const_mul _)).sub
    ((((tail F G).add (tail G F)).const_mul 2).const_mul _)

end entropy_decomposition_determinant.iterative_join_energy
