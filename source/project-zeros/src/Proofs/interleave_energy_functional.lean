module

public import Proofs.crossing_number_shift
import Proofs.fatou_partition_bounds

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace entropy_decomposition_determinant.iterative_join_energy
open filtration_data_field_galois_approximation shifted_valued_lattice valued_lattice
variable {L : Type*} [Lattice L] [shifted_valued_lattice L] (F G H : filtration_data_field_galois_approximation L)

def div_nat_map (β γ : ℝ) : filtration_data_field_galois_approximation L := (F.shift β).inf_2 (G.shift γ)
def term (τ s : ℝ) : filtration_data_field_galois_approximation L := div_nat_map F G (τ * s) (-(1 - τ) * s)
def iterative_join (τ a δ : ℝ) : ℕ → filtration_data_field_galois_approximation L
  | 0 => term F G τ a
  | k + 1 => (iterative_join τ a δ k).sup_2 (term F G τ (a + (k + 1) * δ))
def step_indicator_diff_orthogonal_pair_lattice_steps (s : ℝ) : ℝ := ((F.shift s).inf_2 G).lub_value
def energy_functional (τ s : ℝ) : ℝ :=
  dist H ((F.shift s).inf_2 G) ^ 2 - 2 * (1 - τ) * (s * step_indicator_diff_orthogonal_pair_lattice_steps F G s - ∫ r in (0:ℝ)..s, step_indicator_diff_orthogonal_pair_lattice_steps F G r)

theorem interleave_point_eq_shift_inf (β γ : ℝ) :
    (div_nat_map F G β γ).pt = shifted_valued_lattice.shift β F.pt ⊓ shifted_valued_lattice.shift γ G.pt := rfl

theorem interleave_eq_shift (β γ : ℝ) : div_nat_map F G β γ = ((F.shift (β - γ)).inf_2 G).shift γ := by
  ext1
  rw [interleave_point_eq_shift_inf, shift_pt_simp, inf_pair_pt, shift_pt_simp, OrderIso.map_inf, ← shifted_valued_lattice.shift_add, add_sub_cancel]

theorem dist_sq_interleave_formula (β γ : ℝ) : dist H (div_nat_map F G β γ) ^ 2 = dist H ((F.shift (β - γ)).inf_2 G) ^ 2 +
    2 * γ * (step_indicator_diff_orthogonal_pair_lattice_steps F G (β - γ) - H.lub_value) + γ ^ 2 * rank L := by
  rw [interleave_eq_shift, dist_comm, filtration_data_field_galois_approximation.dist_shift_quadratic_expansion, dist_comm]
  rfl

theorem dist_sq_term_formula (τ s : ℝ) : dist H (term F G τ s) ^ 2 = dist H ((F.shift s).inf_2 G) ^ 2 -
    2 * (1 - τ) * s * (step_indicator_diff_orthogonal_pair_lattice_steps F G s - H.lub_value) + ((1 - τ) * s) ^ 2 * rank L := by
  rw [term, dist_sq_interleave_formula, show τ * s - -(1 - τ) * s = s by ring]
  ring

theorem eq_G_minus (s : ℝ) : step_indicator_diff_orthogonal_pair_lattice_steps F G s = G.lub_value - cross_rel G F s := by
  unfold step_indicator_diff_orthogonal_pair_lattice_steps filtration_data_field_galois_approximation.lub_value filtration_data_field_galois_approximation.cross_rel valued_lattice.rel
  rw [inf_pair_pt, shift_pt_simp, inf_comm]
  ring

theorem shift_symmetry (r : ℝ) : (F.shift (-r)).inf_2 G = ((G.shift r).inf_2 F).shift (-r) := by
  ext1
  simp only [inf_pair_pt, shift_pt_simp, OrderIso.map_inf, shifted_valued_lattice.shift_neg_shift_cancel, inf_comm]

theorem negation_identity_iterative_join_energy (r : ℝ) : step_indicator_diff_orthogonal_pair_lattice_steps F G (-r) = step_indicator_diff_orthogonal_pair_lattice_steps G F r - r * rank L := by
  unfold step_indicator_diff_orthogonal_pair_lattice_steps
  rw [shift_symmetry, filtration_data_field_galois_approximation.height_shift_all_s]
  ring

theorem monotone_iterative_join_energy : Monotone (step_indicator_diff_orthogonal_pair_lattice_steps F G) := fun _ _ h =>
  valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 (inf_le_inf_right _ (filtration_data_field_galois_approximation.filter_point_shift_monotone F h))

theorem clamp_continuous : Continuous (step_indicator_diff_orthogonal_pair_lattice_steps F G) :=
  filtration_data_field_galois_approximation.mean_map_continuous.comp (filtration_data_field_galois_approximation.meet_shift_continuous F G)

private theorem dist_shift_continuous : Continuous fun s => dist H ((F.shift s).inf_2 G) :=
  continuous_const.dist (filtration_data_field_galois_approximation.meet_shift_continuous F G)

theorem continuous_convex_combination (τ : ℝ) : Continuous (energy_functional F G H τ) := by
  have := intervalIntegral.continuous_primitive
    ((clamp_continuous F G).intervalIntegrable (μ := volume)) 0
  have := dist_shift_continuous F G H
  have := clamp_continuous F G
  unfold energy_functional
  fun_prop

theorem continuous_squared_dist_to_H (τ : ℝ) : Continuous fun s => dist H (term F G τ s) ^ 2 := by
  simp_rw [dist_sq_term_formula]
  have := dist_shift_continuous F G H
  have := clamp_continuous F G
  fun_prop

variable {τ : ℝ} (hτ : τ ∈ Icc (0:ℝ) 1)

theorem iterate_point_le_sup (τ a δ : ℝ) {j k : ℕ} (h : j ≤ k) :
    (term F G τ (a + j * δ)).pt ≤ (iterative_join F G τ a δ k).pt := by
  induction k with
  | zero => simp [Nat.le_zero.mp h, iterative_join]
  | succ k ih =>
    rcases Nat.le_succ_iff.mp h with h | rfl
    · exact (ih h).trans le_sup_left
    · simp [iterative_join]

theorem step_function_bounded_step_function_properties_3 {τ a δ : ℝ} {k : ℕ} {x : L} (h : ∀ j ≤ k, (term F G τ (a + j * δ)).pt ≤ x) :
    (iterative_join F G τ a δ k).pt ≤ x := by
  induction k with
  | zero => simpa [iterative_join] using h 0 le_rfl
  | succ k ih =>
    exact sup_le (ih fun j hj => h j (hj.trans k.le_succ)) (by exact_mod_cast h (k + 1) le_rfl)

include hτ

theorem iterate_step_decomposition (a : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) :
    (iterative_join F G τ a δ k).inf_2 (term F G τ (a + (k + 1) * δ)) =
      div_nat_map F G (τ * (a + k * δ)) (-(1 - τ) * (a + (k + 1) * δ)) := by
  have h0 := hτ.1
  have h1 : 0 ≤ 1 - τ := sub_nonneg.mpr hτ.2
  ext1
  refine le_antisymm (le_inf (inf_le_left.trans (step_function_bounded_step_function_properties_3 F G fun j hj =>
    inf_le_left.trans (filtration_data_field_galois_approximation.filter_point_shift_monotone F (by gcongr))))
      (inf_le_right.trans inf_le_right)) (le_inf ?_ ?_)
  · exact (inf_le_inf_left _ (filtration_data_field_galois_approximation.filter_point_shift_monotone G (by nlinarith [mul_nonneg h1 hδ]))).trans
      (iterate_point_le_sup F G τ a δ le_rfl)
  · exact inf_le_inf_right _ (filtration_data_field_galois_approximation.filter_point_shift_monotone F (by nlinarith [mul_nonneg h0 hδ]))

theorem difference_lower_bound (s : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) : dist H (term F G τ s) ^ 2 -
    dist H (div_nat_map F G (τ * (s - δ)) (-(1 - τ) * s)) ^ 2 ≤
      energy_functional F G H τ s - energy_functional F G H τ (s - τ * δ) := by
  have hss : s - τ * δ ≤ s := by nlinarith [mul_nonneg hτ.1 hδ]
  have hc := clamp_continuous F G
  have hint : (s - (s - τ * δ)) * step_indicator_diff_orthogonal_pair_lattice_steps F G (s - τ * δ) ≤
      (∫ r in (0:ℝ)..s, step_indicator_diff_orthogonal_pair_lattice_steps F G r) - ∫ r in (0:ℝ)..(s - τ * δ), step_indicator_diff_orthogonal_pair_lattice_steps F G r := by
    rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
    simpa using intervalIntegral.integral_mono_on (μ := volume)
      (f := fun _ => step_indicator_diff_orthogonal_pair_lattice_steps F G (s - τ * δ)) hss
      intervalIntegrable_const (hc.intervalIntegrable _ _) (fun r hr => monotone_iterative_join_energy F G hr.1)
  rw [dist_sq_interleave_formula, show τ * (s - δ) - -(1 - τ) * s = s - τ * δ by ring, dist_sq_term_formula]
  unfold energy_functional
  nlinarith [mul_le_mul_of_nonneg_left hint (sub_nonneg.mpr hτ.2)]

theorem iterate_squared_dist_bound (a : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) :
    dist H (iterative_join F G τ a δ k) ^ 2 ≤ dist H (term F G τ a) ^ 2 +
      ∑ j ∈ Finset.range k,
        (energy_functional F G H τ (a + (j + 1) * δ) - energy_functional F G H τ (a + (j + 1) * δ - τ * δ)) := by
  induction k with
  | zero => simp [iterative_join]
  | succ k ih =>
    have h := filtration_data_field_galois_approximation.dist_sq_meet_join_inequality H (iterative_join F G τ a δ k) (term F G τ (a + (k + 1) * δ))
    have := difference_lower_bound F G H hτ (a + (k + 1) * δ) hδ
    rw [iterate_step_decomposition F G hτ a hδ k] at h
    rw [show a + ((k:ℝ) + 1) * δ - δ = a + k * δ by ring] at this
    rw [Finset.sum_range_succ, iterative_join]
    linarith

theorem term_lipschitz_bound (s t : ℝ) : rel (term F G τ s).pt (term F G τ t).pt ≤ |s - t| * rank L := by
  simp only [term, interleave_point_eq_shift_inf]
  refine (rel_meet_right_subadditive_modular_lattice_metric_3 _ _ _).trans ((add_le_add
    ((rel_monotone_left inf_le_left _).trans (filtration_data_field_galois_approximation.rel_shift_lipschitz F _ _))
    ((rel_monotone_left inf_le_right _).trans (filtration_data_field_galois_approximation.rel_shift_lipschitz G _ _))).trans ?_)
  rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_neg, abs_of_nonneg hτ.1,
    abs_of_nonneg (sub_nonneg.mpr hτ.2)]
  linarith

omit hτ

theorem symmetric_dist_integral_identity (τ c : ℝ) :
    dist H (term F G τ (-c)) ^ 2 + τ * (energy_functional F G H τ c - energy_functional F G H τ (-c)) =
    (1 - τ) * dist H ((G.shift c).inf_2 F) ^ 2 + τ * dist H ((F.shift c).inf_2 G) ^ 2 -
      τ * (1 - τ) * (2 * (((∫ r in (0:ℝ)..c, cross_rel F G r) - c * cross_rel F G c) +
        ((∫ r in (0:ℝ)..c, cross_rel G F r) - c * cross_rel G F c))) := by
  have e : ∀ (X Y : filtration_data_field_galois_approximation L) r, cross_rel Y X r = Y.lub_value - step_indicator_diff_orthogonal_pair_lattice_steps X Y r := fun X Y r => by
    rw [eq_G_minus]; ring
  have residue_field_alg_instance : ∀ X Y : filtration_data_field_galois_approximation L,
      ∫ r in (0:ℝ)..c, cross_rel Y X r = c * Y.lub_value - ∫ r in (0:ℝ)..c, step_indicator_diff_orthogonal_pair_lattice_steps X Y r := fun X Y => by
    simp_rw [e X Y]
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((clamp_continuous X Y).intervalIntegrable _ _)]
    simp
  have insert_erase_image : ∫ r in (0:ℝ)..(-c), step_indicator_diff_orthogonal_pair_lattice_steps F G r =
      -(∫ r in (0:ℝ)..c, step_indicator_diff_orthogonal_pair_lattice_steps G F r) + rank L * c ^ 2 / 2 := by
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := c) (fun r => step_indicator_diff_orthogonal_pair_lattice_steps F G r)
    simp only [negation_identity_iterative_join_energy, neg_zero] at h
    rw [intervalIntegral.integral_sub ((clamp_continuous G F).intervalIntegrable _ _)
      ((continuous_mul_const _).intervalIntegrable _ _),
      intervalIntegral.integral_mul_const, integral_id,
      intervalIntegral.integral_symm (0:ℝ) (-c)] at h
    linarith
  have hX : dist H ((F.shift (-c)).inf_2 G) ^ 2 =
      dist H ((G.shift c).inf_2 F) ^ 2 - 2 * c * (step_indicator_diff_orthogonal_pair_lattice_steps G F c - H.lub_value) + c ^ 2 * rank L := by
    rw [shift_symmetry, dist_comm, filtration_data_field_galois_approximation.dist_shift_quadratic_expansion, dist_comm]
    unfold step_indicator_diff_orthogonal_pair_lattice_steps
    ring
  unfold energy_functional
  rw [dist_sq_term_formula, hX, negation_identity_iterative_join_energy, insert_erase_image, residue_field_alg_instance F G, residue_field_alg_instance G F, e G F c, e F G c]
  ring

theorem bound_tendsto_limit (τ : ℝ) :
    Tendsto (fun c => dist H (term F G τ (-c)) ^ 2 + τ * (energy_functional F G H τ c - energy_functional F G H τ (-c)))
      atTop (𝓝 ((1 - τ) * dist H F ^ 2 + τ * dist H G ^ 2 - τ * (1 - τ) * dist F G ^ 2)) := by
  simp_rw [symmetric_dist_integral_identity]
  have d (X Y : filtration_data_field_galois_approximation L) := ((tendsto_const_nhds (x := H)).dist (filtration_data_field_galois_approximation.meet_shift_tendsto_G X Y)).pow 2
  have i (X Y : filtration_data_field_galois_approximation L) := antitone_integral_minus_boundary_converges (filtration_data_field_galois_approximation.antitone_step_function_convergence_3 X Y)
    (filtration_data_field_galois_approximation.nonneg_orthogonal_pair_lattice_steps_2 X Y) (filtration_data_field_galois_approximation.integrable_on X Y)
  rw [filtration_data_field_galois_approximation.dist_squared_integral F G, integral_add (filtration_data_field_galois_approximation.integrable_on F G) (filtration_data_field_galois_approximation.integrable_on G F)]
  exact ((tendsto_const_nhds.mul (d G F)).add (tendsto_const_nhds.mul (d F G))).sub
    (tendsto_const_nhds.mul (tendsto_const_nhds.mul ((i F G).add (i G F))))

end entropy_decomposition_determinant.iterative_join_energy
