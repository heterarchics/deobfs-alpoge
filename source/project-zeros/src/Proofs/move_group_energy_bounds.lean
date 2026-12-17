module
public import Proofs.step_function_bounded
public import Proofs.midpoint_minimizer_projection

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace partition_degree_bounds
variable {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) (ν : A.geometric_data) {B : ℕ} (c : Nat.Primes → Fin B) {a : ℝ} {y z : A.M.F}

def move (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) : A.geometric_data :=
  ⟨ν.supp, fun ℓ => g • ν.n ℓ, fun ℓ => (A.degree_scalar_mul_add_log ℓ g _).1.trans (ν.lub_value ℓ)⟩
def color_indicator (s : Finset (Fin B)) : A.geometric_data := ⟨ν.supp.filter fun ℓ => c ℓ ∈ s, ν.n, ν.lub_value⟩
def size (i : Fin B) : ℝ := ∑ ℓ ∈ ν.supp with c ℓ = i, dist (ν.n ℓ) filtration_data_field_galois_approximation.o * Real.log ℓ

theorem log_prime_nonneg_height_and_prime_bounds (ℓ : Nat.Primes) : 0 ≤ Real.log ℓ := Real.log_natCast_nonneg _

theorem size_nonneg_energy_approximation_bounds (i : Fin B) : 0 ≤ size ν c i :=
  Finset.sum_nonneg fun ℓ _ => mul_nonneg dist_nonneg (log_prime_nonneg_height_and_prime_bounds ℓ)

theorem move_preserves_size (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (i : Fin B) : size (move ν g) c i = size ν c i := by
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  show dist (g • ν.n ℓ) filtration_data_field_galois_approximation.o * _ = _
  conv_lhs => rw [← (A.degree_scalar_mul_add_log ℓ g (ν.n ℓ)).2]
  rw [_root_.dist_smul]

theorem univ_eq_nu : color_indicator ν c .univ = ν := by
  cases ν
  simp [color_indicator]

theorem distance_invariant_under_move_energy_approximation_bounds_3 (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (hy : A.finite_step_range_condition y) : d.corrected_integral_def (move ν g) (A.toadmissible_structure_entropy_decomposition_determinant.cyclic_permutation g y) = d.corrected_integral_def ν y := by
  simp only [entropy_structure.corrected_integral_def, move, d.degree_invariant_under_torsor g hy, (A.pl_action_and_bilinear_form _ g y y _).2]

theorem distance_invariant_fixed_support {g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant} (h : ∀ ℓ ∈ ν.supp, g • ν.n ℓ = ν.n ℓ) (hy : A.finite_step_range_condition y) :
    d.corrected_integral_def ν (A.toadmissible_structure_entropy_decomposition_determinant.cyclic_permutation g y) = d.corrected_integral_def ν y := by
  simp only [entropy_structure.corrected_integral_def, d.degree_invariant_under_torsor g hy]
  refine congrArg (d.D y - ·) (Finset.sum_congr rfl fun ℓ hℓ => ?_)
  conv_lhs => rw [← h ℓ hℓ]
  rw [(A.pl_action_and_bilinear_form ℓ g y y _).2]

theorem diophantine_approx_preserved_under_action (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) {δ R : ℝ} (h : step_function_is_staircase y δ R) : step_function_is_staircase (A.toadmissible_structure_entropy_decomposition_determinant.cyclic_permutation g y) δ R := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [A.toadmissible_structure_entropy_decomposition_determinant.step_commutes_with_group_action_admissible_group_action, A.toadmissible_structure_entropy_decomposition_determinant.step_commutes_with_group_action_admissible_group_action, h1 a]
  · rw [A.toadmissible_structure_entropy_decomposition_determinant.step_commutes_with_group_action_admissible_group_action, h2]
    exact matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_top_hom_submodule_lattice_action_3 _
  · rw [A.toadmissible_structure_entropy_decomposition_determinant.step_commutes_with_group_action_admissible_group_action, h3 a ha]
    exact matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_bot_hom_submodule_lattice_action_3 _

theorem commutes_with_action_energy_approximation_bounds (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (y : A.M.F) : (A.toadmissible_structure_entropy_decomposition_determinant.cyclic_permutation g y).is_rat_of = A.toadmissible_structure_entropy_decomposition_determinant.cyclic_permutation g y.is_rat_of := by
  show (A.toadmissible_structure_entropy_decomposition_determinant.cyclic_permutation g y).translate_step (-(A.toadmissible_structure_entropy_decomposition_determinant.cyclic_permutation g y).step_mean) = _
  rw [A.toadmissible_structure_entropy_decomposition_determinant.invariant_under_group_action_admissible_group_action_2, ← A.toadmissible_structure_entropy_decomposition_determinant.commutes_with_group_action]
  rfl

theorem invariant_under_action_energy_approximation_bounds (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (y : A.M.F) : norm_from_origin (A.toadmissible_structure_entropy_decomposition_determinant.cyclic_permutation g y).is_rat_of = norm_from_origin y.is_rat_of := by
  rw [commutes_with_action_energy_approximation_bounds]
  show dist _ 0 = dist _ 0
  conv_lhs => rw [← A.toadmissible_structure_entropy_decomposition_determinant.action_fixes_zero g]
  exact (A.toadmissible_structure_entropy_decomposition_determinant.action_isometry_admissible_group_action g).dist_eq _ _

theorem bilinear_form_lipschitz_bound_energy_approximation_bounds_3 (ℓ : Nat.Primes) (y z : A.M.F) :
    (A.pl ℓ).b y (ν.n ℓ) - (A.pl ℓ).b z (ν.n ℓ) ≤ dist y.is_rat_of z.is_rat_of * dist (ν.n ℓ) filtration_data_field_galois_approximation.o := by
  have h := ((A.pl ℓ).g_lipschitz_and_bilinear_bound y z).2.2.2.2 (ν.n ℓ) filtration_data_field_galois_approximation.o (ν.lub_value ℓ) (A.pl ℓ).rank_zero_eq_zero
  rw [(A.pl ℓ).b_at_origin_is_zero, (A.pl ℓ).b_at_origin_is_zero, sub_self, sub_zero] at h
  exact le_of_abs_le h

theorem distance_from_partial_construction_bound (ha : ∀ i, size ν c i ≤ a) (s : Finset (Fin B)) (hy : A.finite_step_range_condition y) :
    -d.corrected_integral_def (color_indicator ν c s) y ≤ B * a * norm_from_origin y.is_rat_of := by
  have tot : ∑ ℓ ∈ ν.supp, dist (ν.n ℓ) filtration_data_field_galois_approximation.o * Real.log ℓ ≤ B * a := by
    rw [← Finset.sum_fiberwise ν.supp c]
    exact (Finset.sum_le_sum fun i _ => (ha i : size ν c i ≤ a)).trans (by simp)
  have reindex_valuation : ∀ ℓ ∈ (color_indicator ν c s).supp, Real.log ℓ * (A.pl ℓ).b y (ν.n ℓ) ≤
      norm_from_origin y.is_rat_of * (dist (ν.n ℓ) filtration_data_field_galois_approximation.o * Real.log ℓ) := fun ℓ _ => by
    nlinarith [le_of_abs_le ((A.pl ℓ).bilinear_form_bounded_by_norm_times_distance y (ν.n ℓ)), log_prime_nonneg_height_and_prime_bounds ℓ]
  have sub : ∑ ℓ ∈ (color_indicator ν c s).supp, dist (ν.n ℓ) filtration_data_field_galois_approximation.o * Real.log ℓ ≤ B * a :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun ℓ _ _ => mul_nonneg dist_nonneg (log_prime_nonneg_height_and_prime_bounds ℓ)).trans tot
  have := Finset.sum_le_sum reindex_valuation
  rw [← Finset.mul_sum] at this
  simp only [entropy_structure.corrected_integral_def, color_indicator] at *
  nlinarith [d.nonneg_D_when_N_zero hy, norm_nonneg_normed_cone_structure_3 y.is_rat_of]

theorem difference_log_formula (Λ : ℝ) (i : Fin B) (y : A.M.F) :
    min_gap_nnreal d (color_indicator ν c .univ) Λ y - min_gap_nnreal d (color_indicator ν c (Finset.univ.erase i)) Λ y =
      ∑ ℓ ∈ ν.supp with c ℓ = i, Real.log ℓ * (A.pl ℓ).b y (ν.n ℓ) := by
  simp only [min_gap_nnreal, entropy_structure.corrected_integral_def, color_indicator, Finset.mem_univ, Finset.filter_true_of_mem fun _ _ => trivial,
    Finset.mem_erase, and_true]
  rw [← Finset.sum_filter_add_sum_filter_not ν.supp (fun ℓ => c ℓ = i)]
  ring

theorem difference_lipschitz (ha : ∀ i, size ν c i ≤ a) (Λ : ℝ) (i : Fin B) (y z : A.M.F) :
    (min_gap_nnreal d (color_indicator ν c .univ) Λ y - min_gap_nnreal d (color_indicator ν c (Finset.univ.erase i)) Λ y) -
      (min_gap_nnreal d (color_indicator ν c .univ) Λ z - min_gap_nnreal d (color_indicator ν c (Finset.univ.erase i)) Λ z) ≤ a * dist y.is_rat_of z.is_rat_of := by
  rw [difference_log_formula, difference_log_formula, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ ℓ ∈ ν.supp with c ℓ = i, dist y.is_rat_of z.is_rat_of * (dist (ν.n ℓ) filtration_data_field_galois_approximation.o * Real.log ℓ) :=
        Finset.sum_le_sum fun ℓ _ => by
          have := mul_le_mul_of_nonneg_left (bilinear_form_lipschitz_bound_energy_approximation_bounds_3 ν ℓ y z) (log_prime_nonneg_height_and_prime_bounds ℓ)
          linarith
    _ = size ν c i * dist y.is_rat_of z.is_rat_of := by rw [size, ← Finset.mul_sum, mul_comm]
    _ ≤ a * dist y.is_rat_of z.is_rat_of := mul_le_mul_of_nonneg_right (ha i) dist_nonneg

theorem antitone_in_set_energy_approximation_bounds {I J : Finset pair_index_type_entropy_decomposition_determinant} (h : I ⊆ J) : stab_u_alpha (rescaled_eta J) ≤ stab_u_alpha (rescaled_eta I) :=
  fun _ hg ω => funext fun n => congrFun (hg ω) ⟨n.1, h n.2⟩

theorem fixed_point_invariance_of_integral {I : Fin B → Finset pair_index_type_entropy_decomposition_determinant} (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ stab_u_alpha (rescaled_eta (I (c ℓ))), h • ν.n ℓ = ν.n ℓ)
    (Λ : ℝ) (s : Finset (Fin B)) {g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant} (hg : g ∈ stab_u_alpha (rescaled_eta (s.biUnion I))) (hy : A.finite_step_range_condition y) :
    min_gap_nnreal d (color_indicator ν c s) Λ (A.toadmissible_structure_entropy_decomposition_determinant.cyclic_permutation g y) = min_gap_nnreal d (color_indicator ν c s) Λ y := by
  have fix : ∀ ℓ ∈ (color_indicator ν c s).supp, g • (color_indicator ν c s).n ℓ = (color_indicator ν c s).n ℓ := fun ℓ hℓ => by
    obtain ⟨hℓ, hs⟩ := Finset.mem_filter.1 hℓ
    exact fixed ℓ hℓ g (antitone_in_set_energy_approximation_bounds (Finset.subset_biUnion_of_mem I hs) hg)
  simp only [min_gap_nnreal, distance_invariant_fixed_support d _ fix hy, invariant_under_action_energy_approximation_bounds]

theorem inverse_error_bounded [NeZero B] {I : Fin B → Finset pair_index_type_entropy_decomposition_determinant} (hI : Pairwise fun i j => Disjoint (I i) (I j))
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ stab_u_alpha (rescaled_eta (I (c ℓ))), h • ν.n ℓ = ν.n ℓ) (ha : ∀ i, size ν c i ≤ a)
    {C δ Λ ε : ℝ} (hC : d.joint_deficiency_lower_bound C) (hδ : 0 < δ) (hΛ : 0 < Λ) (hε : 0 < ε) {r : ℕ} (hr : δ ≤ r * δ)
    (err : C * (r * δ) * Real.log (2 * (r * δ) / δ) / 2 + 3 / 2 * Λ * (r * δ) * δ ≤ ε)
    (hz : z ∈ Parameters A δ (r * δ)) :
    ∃ t, t ^ 2 ≤ B * (2 * a / Λ + 8 * √(ε / Λ)) ^ 2 ∧ -d.corrected_integral_def ν z ≤ Λ / 2 * norm_from_origin z.is_rat_of ^ 2 + ε + B * a * t := by
  have ha0 : 0 ≤ a := (size_nonneg_energy_approximation_bounds ν c 0).trans (ha 0)
  have up : ∀ s, ∀ y ∈ Parameters A δ (r * δ), min_gap_nnreal d (color_indicator ν c s) Λ y ≤ B * a * norm_from_origin y.is_rat_of := fun s y
      hy => by
    have := distance_from_partial_construction_bound d ν c ha s hy.1
    simp only [min_gap_nnreal]
    nlinarith [norm_nonneg_normed_cone_structure_3 y.is_rat_of]
  obtain ⟨y, hy, hmax, q, hq, hdist⟩ := fixed_point_approximation_bound (X := A.M.F)
    ⟨0, fun g => (A.toadmissible_structure_entropy_decomposition_determinant.smul_eq_smul_def g 0).trans (A.toadmissible_structure_entropy_decomposition_determinant.action_fixes_zero g)⟩ hI ⟨z, hz⟩
    (π := step_function_structure_entropy_decomposition_determinant.is_rat_of) (fun g y hy => by
      rw [A.toadmissible_structure_entropy_decomposition_determinant.smul_eq_smul_def]
      exact ⟨hy.1.cyclic_permutation g, diophantine_approx_preserved_under_action g hy.2⟩)
    (fun g y => by rw [A.toadmissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, A.toadmissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, commutes_with_action_energy_approximation_bounds]) hΛ hε ha0
    (Ψ := fun s => min_gap_nnreal d (color_indicator ν c s) Λ)
    (fun s => ⟨⟨B * a * (r * δ), by
        rintro _ ⟨y, hy, rfl⟩
        exact (up s y hy).trans (mul_le_mul_of_nonneg_left
          (bounded_implies_diameter_bound (sub_unit_trivial A) (hδ.le.trans hr) hy.2) (by positivity))⟩,
      fun y hy w hw => by
        obtain ⟨u, hu, hle⟩ := midpoint_convexity_bound_energy_approximation_bounds d (color_indicator ν c s) hC hδ hΛ.le hr hy hw
        exact ⟨u, hu, by linarith⟩⟩)
    (fun s g hg y hy => by rw [A.toadmissible_structure_entropy_decomposition_determinant.smul_eq_smul_def]; exact fixed_point_invariance_of_integral d ν c fixed Λ s hg hy.1)
    (fun i y _ w _ => difference_lipschitz d ν c ha Λ i y w)
  have q0 : q.is_rat_of = 0 := A.invariant_element_is_zero q fun g => (A.toadmissible_structure_entropy_decomposition_determinant.smul_eq_smul_def g q).symm.trans (hq g)
  have finite_product : norm_from_origin y.is_rat_of ≤ dist y.is_rat_of q := by
    have := step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist (sub_unit_trivial A) y.is_rat_of q
    rwa [step_function_structure_entropy_decomposition_determinant.valuation_idempotent (sub_unit_trivial A), q0] at this
  refine ⟨norm_from_origin y.is_rat_of, ?_, ?_⟩
  · rw [← Fintype.card_fin B]
    exact (pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 _) finite_product 2).trans hdist
  · have h1 := hmax z hz
    have h2 := up .univ y hy
    simp only [min_gap_nnreal, univ_eq_nu] at h1 h2
    nlinarith [norm_nonneg_normed_cone_structure_3 y.is_rat_of]

end partition_degree_bounds
end entropy_decomposition_determinant
