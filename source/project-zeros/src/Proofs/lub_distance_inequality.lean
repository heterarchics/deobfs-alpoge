module

public import Proofs.coupling_measure_metric
import Proofs.fatou_partition_bounds
import Proofs.complete_metric_shift_bound
import Proofs.interleave_energy_functional

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace entropy_decomposition_determinant.iterative_join_energy
open filtration_data_field_galois_approximation shifted_valued_lattice valued_lattice
variable {L : Type*} [Lattice L] [shifted_valued_lattice L]

private theorem tendsto_lub_relative {S : Set L} (ne : S.Nonempty) {M : L} (hM : IsLUB S M)
    {J : ℕ → L} (le : ∀ n, J n ≤ M) (h : ∀ x ∈ S, Tendsto (fun n => rel x (J n)) atTop (𝓝 0)) :
    Tendsto (fun n => D1_lt_d (J n) M) atTop (𝓝 0) := by
  let T : Set L := {y | y ≤ M ∧ Tendsto (fun n => rel y (J n)) atTop (𝓝 0)}
  have hST : S ⊆ T := fun x hx => ⟨hM.1 hx, h x hx⟩
  have hsup : SupClosed T := fun y hy z hz => ⟨sup_le hy.1 hz.1,
    squeeze_zero (fun _ => rel_nonneg_modular_lattice_metric_3 _ _) (fun _ => rel_join_left_subadditive_modular_lattice_metric_3 _ _ _)
      (by simpa using hy.2.add hz.2)⟩
  obtain ⟨b, hb, hvb⟩ := submodule_set_has_lub hsup.directedOn (ne.mono hST)
    ⟨val M, by rintro _ ⟨y, hy, rfl⟩; exact val_monotone_orthogonal_pair_lattice_steps_3 hy.1⟩
  obtain rfl : b = M := hb.unique ⟨fun y hy => hy.1, fun z hz => hM.2 fun x hx => hz (hST hx)⟩
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨_, ⟨y, hy, rfl⟩, hy', -⟩ := hvb.exists_between (sub_lt_self (val b) (half_pos hε))
  refine (Metric.tendsto_atTop.1 hy.2 _ (half_pos hε)).imp fun N hN n hn => ?_
  have h1 := hN n hn
  rw [Real.dist_0_eq_abs, abs_of_nonneg (rel_nonneg_modular_lattice_metric_3 _ _), valued_lattice.rel] at h1
  rw [Real.dist_0_eq_abs, abs_of_nonneg (dist_nonneg_modular_lattice_metric _ _), dist_of_le (le n)]
  linarith [val_monotone_orthogonal_pair_lattice_steps_3 (inf_le_right : y ⊓ J n ≤ J n)]

variable (F G : filtration_data_field_galois_approximation L) {τ : ℝ} (hτ : τ ∈ Icc (0:ℝ) 1)
include hτ

private theorem zj_minus_delta_bound : ∃ M : filtration_data_field_galois_approximation L, IsLUB (range fun s => (term F G τ s).pt) M.pt := by
  set R := range fun s => (term F G τ s).pt
  have bound_monotone_exponent : F.pt ⊔ G.pt ∈ upperBounds R := by
    rintro _ ⟨s, rfl⟩
    simp only [term, interleave_point_eq_shift_inf]
    rcases le_total 0 s with hs | hs
    · refine le_sup_of_le_right (inf_le_right.trans ?_)
      simpa [shift_zero_eq_id_lattice_rank_shift_3] using G.filter_point_shift_monotone (show -(1 - τ) * s ≤ 0 by nlinarith [hτ.2])
    · refine le_sup_of_le_left (inf_le_left.trans ?_)
      simpa [shift_zero_eq_id_lattice_rank_shift_3] using F.filter_point_shift_monotone (show τ * s ≤ 0 by nlinarith [hτ.1])
  have h0 : (term F G τ 0).pt ∈ R := ⟨0, rfl⟩
  obtain ⟨b, hb, -⟩ := submodule_set_has_lub (s := lowerBounds (upperBounds R))
    (SupClosed.directedOn fun y hy z hz u hu => sup_le (hy hu) (hz hu)) ⟨_, fun u hu => hu h0⟩
    ⟨val (F.pt ⊔ G.pt), by rintro _ ⟨y, hy, rfl⟩; exact val_monotone_orthogonal_pair_lattice_steps_3 (hy bound_monotone_exponent)⟩
  have h_ceil_bound_13 : IsLUB R b :=
    ⟨fun x hx => hb.1 fun u hu => hu hx, fun u hu => hb.2 fun y hy => hy hu⟩
  have hlo : (F.inf_2 G).pt ≤ b := by simpa [term, interleave_point_eq_shift_inf, shifted_valued_lattice.shift_zero_eq_id_lattice_rank_shift_3] using h_ceil_bound_13.1 h0
  have hhi : b ≤ (F.sup_2 G).pt := by simpa using h_ceil_bound_13.2 bound_monotone_exponent
  obtain ⟨f₁, f₂⟩ := filtration_data_field_galois_approximation.rel_between_filters_integrable hlo hhi
  refine ⟨⟨b, fun s hs => h_ceil_bound_13.2 ?_, f₁, f₂⟩, h_ceil_bound_13⟩
  rintro _ ⟨t, rfl⟩
  exact ((term F G τ t).chain s hs).trans ((shifted_valued_lattice.shift s).monotone (h_ceil_bound_13.1 ⟨t, rfl⟩))

private theorem lub_distance_inequality {M : filtration_data_field_galois_approximation L} (hM : IsLUB (range fun s => (term F G τ s).pt) M.pt)
    (H : filtration_data_field_galois_approximation L) : dist H M ^ 2 ≤
      (1 - τ) * dist H F ^ 2 + τ * dist H G ^ 2 - τ * (1 - τ) * dist F G ^ 2 := by
  choose a δ k hδ h_delta_bound_4 ha hb hsum using fun n : ℕ =>
    approximate_partition_bound (a := -((n:ℝ) + 1)) (b := (n:ℝ) + 1) (ε := 1 / ((n:ℝ) + 1))
      (continuous_squared_dist_to_H F G H τ) (continuous_convex_combination F G H τ) (by linarith) hτ (by positivity)
  have hlim : Tendsto (fun n => D1_lt_d (iterative_join F G τ (a n) (δ n) (k n)).pt M.pt) atTop (𝓝 0) := by
    refine tendsto_lub_relative (range_nonempty _) hM
      (fun n => step_function_bounded_step_function_properties_3 F G fun j _ => hM.1 ⟨_, rfl⟩) ?_
    rintro _ ⟨s, rfl⟩
    refine squeeze_zero' (Eventually.of_forall fun _ => rel_nonneg_modular_lattice_metric_3 _ _) ?_
      (by simpa only [zero_mul] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (rank L))
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |s|] with n hn
    have e1 : 1 / ((n:ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
    obtain ⟨j, hj, hj'⟩ := grid_point_proximity (a := a n) (t := s) (k := k n) (hδ n)
      (by linarith [ha n, neg_abs_le s]) (by linarith [hb n, le_abs_self s])
    refine (rel_triangle_ineq _ (term F G τ (a n + j * δ n)).pt _).trans ?_
    rw [rel_zero_of_le (iterate_point_le_sup F G τ (a n) (δ n) hj), add_zero]
    exact (term_lipschitz_bound F G hτ _ _).trans
      (mul_le_mul_of_nonneg_right (hj'.trans (h_delta_bound_4 n)) tau_r_product_nonneg)
  have hc := ((bound_tendsto_limit F G H τ).comp (tendsto_atTop_add_const_right atTop (1:ℝ)
    tendsto_natCast_atTop_atTop)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine le_of_forall_pos_le_add fun η hη => limit_distance_bound hlim H ?_
  filter_upwards [hc.eventually (gt_mem_nhds (add_lt_add_right hη _))] with n hn
  exact ((iterate_squared_dist_bound F G H hτ (a n) (hδ n).le (k n)).trans (hsum n)).trans hn.le

theorem exists_lub_with_distance_bound : ∃ M : filtration_data_field_galois_approximation L,
    IsLUB (range fun s => shifted_valued_lattice.shift (τ * s) F.pt ⊓ shifted_valued_lattice.shift (-(1 - τ) * s) G.pt) M.pt ∧
    ∀ H, dist H M ^ 2 ≤ (1 - τ) * dist H F ^ 2 + τ * dist H G ^ 2 - τ * (1 - τ) * dist F G ^ 2 := by
  obtain ⟨M, hM⟩ := zj_minus_delta_bound F G hτ
  exact ⟨M, by simpa only [term, interleave_point_eq_shift_inf] using hM, lub_distance_inequality F G hτ hM⟩

end entropy_decomposition_determinant.iterative_join_energy
