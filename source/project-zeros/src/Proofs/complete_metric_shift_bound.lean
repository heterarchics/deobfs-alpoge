module

public import Proofs.crossing_number_shift
import Proofs.fatou_partition_bounds

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace entropy_decomposition_determinant.iterative_join_energy
open filtration_data_field_galois_approximation shifted_valued_lattice valued_lattice
variable {L : Type*} [Lattice L] [shifted_valued_lattice L]

theorem distance_shift_invariant (s : ℝ) (a b : L) : D1_lt_d (shifted_valued_lattice.shift s a) (shifted_valued_lattice.shift s b) = D1_lt_d a b := by
  simp only [dist_eq_rel_add, shift_preserves_relation_shift_action_properties]

theorem rel_lipschitz_iterative_join_energy_3 (a a' b b' : L) : |rel a b - rel a' b'| ≤ D1_lt_d a a' + D1_lt_d b b' := by
  rw [dist_eq_rel_add, dist_eq_rel_add, abs_le]
  constructor <;> linarith [rel_triangle_ineq a a' b, rel_triangle_ineq a' b' b, rel_triangle_ineq a' a b',
    rel_triangle_ineq a b b', rel_nonneg_modular_lattice_metric_3 a a', rel_nonneg_modular_lattice_metric_3 a' a, rel_nonneg_modular_lattice_metric_3 b b', rel_nonneg_modular_lattice_metric_3 b' b]

private theorem integrability_of_rel_shift_sum {A : ℕ → filtration_data_field_galois_approximation L} {a : L}
    (lim : Tendsto (fun n => D1_lt_d (A n).pt a) atTop (𝓝 0))
    (H : filtration_data_field_galois_approximation L) {c : ℝ} (hc : ∀ᶠ n in atTop, dist H (A n) ^ 2 ≤ c) :
    IntegrableOn (fun r => rel H.pt (shift r a) + rel a (shift r H.pt)) (Ioi 0) ∧
      ∫ r in Ioi 0, (rel H.pt (shift r a) + rel a (shift r H.pt)) ≤ c / 2 := by
  have key : ∀ n r, ‖(filtration_data_field_galois_approximation.cross_rel H (A n) r + filtration_data_field_galois_approximation.cross_rel (A n) H r) -
      (rel H.pt (shift r a) + rel a (shift r H.pt))‖ ≤ 2 * D1_lt_d (A n).pt a := fun n r => by
    have h1 := rel_lipschitz_iterative_join_energy_3 H.pt H.pt (shift r (A n).pt) (shift r a)
    have h2 := rel_lipschitz_iterative_join_energy_3 (A n).pt a (shift r H.pt) (shift r H.pt)
    simp only [dist_self_eq_zero_modular_lattice_metric, distance_shift_invariant, zero_add, add_zero] at h1 h2
    rw [Real.norm_eq_abs, filtration_data_field_galois_approximation.cross_rel, filtration_data_field_galois_approximation.cross_rel, add_sub_add_comm, two_mul]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  refine fatou_lemma_measure (μ := volume.restrict (Ioi 0))
    (f := fun n r => filtration_data_field_galois_approximation.cross_rel H (A n) r + filtration_data_field_galois_approximation.cross_rel (A n) H r)
    (fun n => (filtration_data_field_galois_approximation.integrable_on _ _).add (filtration_data_field_galois_approximation.integrable_on _ _))
    (fun n r => add_nonneg (filtration_data_field_galois_approximation.nonneg_orthogonal_pair_lattice_steps_2 _ _ _) (filtration_data_field_galois_approximation.nonneg_orthogonal_pair_lattice_steps_2 _ _ _))
    (fun r => tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun n => norm_nonneg _) (key · r) (by simpa using lim.const_mul 2)))
    (hc.mono fun n hn => ?_)
  rw [filtration_data_field_galois_approximation.dist_squared_integral] at hn
  linarith

theorem limit_distance_bound {A : ℕ → filtration_data_field_galois_approximation L} {B : filtration_data_field_galois_approximation L}
    (lim : Tendsto (fun n => D1_lt_d (A n).pt B.pt) atTop (𝓝 0))
    (H : filtration_data_field_galois_approximation L) {c : ℝ} (hc : ∀ᶠ n in atTop, dist H (A n) ^ 2 ≤ c) : dist H B ^ 2 ≤ c := by
  simp only [filtration_data_field_galois_approximation.dist_squared_integral, filtration_data_field_galois_approximation.cross_rel]
  linarith [(integrability_of_rel_shift_sum lim H hc).2]

theorem existence_of_point_in_space {A : ℕ → filtration_data_field_galois_approximation L} {a : L}
    (lim : Tendsto (fun n => D1_lt_d (A n).pt a) atTop (𝓝 0))
    {c : ℝ} (hc : ∀ᶠ n in atTop, dist o (A n) ^ 2 ≤ c) : ∃ B : filtration_data_field_galois_approximation L, B.pt = a := by
  have ha : ∀ s, 0 ≤ s → a ≤ shift s a := fun s hs =>
    valued_lattice.tendsto_le_of_eventually_le_modular_lattice_metric_3 (a := fun n => (A n).pt) (b := fun n => shift s (A n).pt)
      lim (by simpa only [distance_shift_invariant] using lim) (Eventually.of_forall fun n => (A n).chain s hs)
  obtain ⟨hg, -⟩ := integrability_of_rel_shift_sum lim o hc
  refine ⟨⟨a, ha, ?_, ?_⟩, rfl⟩
  · exact filtration_data_field_galois_approximation.integrable_rel_shift_dominated a shifted_valued_lattice.shift_ge_base hg
      fun r => le_add_of_nonneg_left (valued_lattice.rel_nonneg_modular_lattice_metric_3 _ _)
  · exact filtration_data_field_galois_approximation.integrable_rel_shift_dominated shifted_valued_lattice.base ha hg
      fun r => le_add_of_nonneg_right (valued_lattice.rel_nonneg_modular_lattice_metric_3 _ _)

theorem complete_space_of_sub : CompleteSpace (filtration_data_field_galois_approximation L) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  obtain ⟨b, hb⟩ := valued_lattice.phi_limit_full (fun n => (u n).pt) fun ε hε => by
    obtain ⟨k, hk⟩ := Metric.cauchySeq_iff.1 hu (ε / (√(rank L) + 1)) (by positivity)
    refine ⟨k, fun m hm n hn => (filtration_data_field_galois_approximation.map_contracting _ _).trans_lt ?_⟩
    have := hk m hm n hn
    rw [lt_div_iff₀ (by positivity)] at this
    nlinarith [dist_nonneg (x := u m) (y := u n)]
  obtain ⟨R, -, hR⟩ := cauchySeq_bdd hu
  obtain ⟨B, hB⟩ := existence_of_point_in_space (c := (dist o (u 0) + R) ^ 2) hb
    (Eventually.of_forall fun n => by
      gcongr
      linarith [dist_triangle o (u 0) (u n), hR 0 n])
  subst hB
  refine ⟨B, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.1 hu (ε / 2) (by positivity)
  refine ⟨M, fun n hn => ?_⟩
  have h := limit_distance_bound hb (u n) (c := (ε / 2) ^ 2)
    (eventually_atTop.2 ⟨M, fun m hm => by gcongr; exact (hM n hn m hm).le⟩)
  nlinarith [dist_nonneg (x := u n) (y := B)]

end entropy_decomposition_determinant.iterative_join_energy
