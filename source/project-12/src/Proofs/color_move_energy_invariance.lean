module

public import Proofs.half_step_staircase_property
public import Proofs.midpoint_near_optimal

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace partition_degree_bounds
variable {A : adelic_structure} (d : entropy_structure A) (ν : A.geometric_data) {B : ℕ} (c : Nat.Primes → Fin B) {a : ℝ} {y z : A.M.F}

def move (g : mem_gauss_valuation_set pair_index_type_entropy_decomposition_determinant) : A.geometric_data :=
  ⟨ν.supp, fun ℓ => g • ν.n ℓ, fun ℓ => (A.degree_scalar_mult ℓ g _).1.trans (ν.atom_2 ℓ)⟩
def color_indicator (s : Finset (Fin B)) : A.geometric_data := ⟨ν.supp.filter fun ℓ => c ℓ ∈ s, ν.n, ν.atom_2⟩
def size (i : Fin B) : ℝ := ∑ ℓ ∈ ν.supp with c ℓ = i, dist (ν.n ℓ) shift_admissible_point.o * Real.log ℓ

theorem log_prime_nonneg_energy_approximation_bounds (ℓ : Nat.Primes) : 0 ≤ Real.log ℓ := Real.log_natCast_nonneg _

theorem size_nonneg_energy_approximation_bounds (i : Fin B) : 0 ≤ size ν c i :=
  Finset.sum_nonneg fun ℓ _ => mul_nonneg dist_nonneg (log_prime_nonneg_energy_approximation_bounds ℓ)

theorem size_invariant_under_move (g : mem_gauss_valuation_set pair_index_type_entropy_decomposition_determinant) (i : Fin B) : size (move ν g) c i = size ν c i :=
  Finset.sum_congr rfl fun ℓ _ => by
    rw [← dist_smul g (ν.n ℓ), (A.degree_scalar_mult ℓ g (ν.n ℓ)).2]; rfl

theorem reweight_univ_eq_nu : color_indicator ν c .univ = ν := by simp [color_indicator]

theorem distance_invariant_under_move_energy_approximation_bounds_2 (g : mem_gauss_valuation_set pair_index_type_entropy_decomposition_determinant) (hy : A.finite_step_range_condition y) : d.deficiency_minus_weighted_log (move ν g) (A.toadmissible_structure_entropy_decomposition_determinant.map_scalar_mult g y) = d.deficiency_minus_weighted_log ν y := by
  rw [entropy_structure.deficiency_minus_weighted_log, entropy_structure.deficiency_minus_weighted_log, d.degree_invariant_under_torsor g hy]
  exact congrArg _ (Finset.sum_congr rfl fun ℓ _ => congrArg _ (A.embed_equivariant ℓ g y y _).2)

theorem distance_invariant_under_fixed_action {g : mem_gauss_valuation_set pair_index_type_entropy_decomposition_determinant} (h : ∀ ℓ ∈ ν.supp, g • ν.n ℓ = ν.n ℓ) (hy : A.finite_step_range_condition y) :
    d.deficiency_minus_weighted_log ν (A.toadmissible_structure_entropy_decomposition_determinant.map_scalar_mult g y) = d.deficiency_minus_weighted_log ν y := by
  rw [← distance_invariant_under_move_energy_approximation_bounds_2 d ν g hy]
  exact congrArg _ (Finset.sum_congr rfl fun ℓ hℓ => congrArg _ (congrArg _ (h ℓ hℓ).symm))

theorem preserves_under_move (g : mem_gauss_valuation_set pair_index_type_entropy_decomposition_determinant) {δ R : ℝ} (h : step_function_is_staircase y δ R) : step_function_is_staircase (A.toadmissible_structure_entropy_decomposition_determinant.map_scalar_mult g y) δ R :=
  ⟨fun a => congrArg ((A.act.hom g).app Unit) (h.1 a),
    (congrArg ((A.act.hom g).app Unit) h.2.1).trans (map_top _),
    fun a ha => (congrArg ((A.act.hom g).app Unit) (h.2.2 a ha)).trans (map_bot _)⟩

theorem commutes_with_move (g : mem_gauss_valuation_set pair_index_type_entropy_decomposition_determinant) (y : A.M.F) : (A.toadmissible_structure_entropy_decomposition_determinant.map_scalar_mult g y).shift_by_neg_mean = A.toadmissible_structure_entropy_decomposition_determinant.map_scalar_mult g y.shift_by_neg_mean := by
  rw [step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, A.toadmissible_structure_entropy_decomposition_determinant.action_preserves_admissible_group_action]; rfl

theorem invariant_under_move_energy_approximation_bounds (g : mem_gauss_valuation_set pair_index_type_entropy_decomposition_determinant) (y : A.M.F) : norm_from_origin (A.toadmissible_structure_entropy_decomposition_determinant.map_scalar_mult g y).shift_by_neg_mean = norm_from_origin y.shift_by_neg_mean := by
  rw [commutes_with_move, norm_from_origin, norm_from_origin, ← (A.toadmissible_structure_entropy_decomposition_determinant.action_isometry_admissible_group_action g).dist_eq y.shift_by_neg_mean 0, A.toadmissible_structure_entropy_decomposition_determinant.action_fixes_zero]

theorem bilinear_form_lipschitz_bound_energy_approximation_bounds_2 (ℓ : Nat.Primes) (y z : A.M.F) :
    (A.pl ℓ).b y (ν.n ℓ) - (A.pl ℓ).b z (ν.n ℓ) ≤ dist y.shift_by_neg_mean z.shift_by_neg_mean * dist (ν.n ℓ) shift_admissible_point.o := by
  have := ((A.pl ℓ).norm_map_lipschitz_and_bilinear_bounds y z).2.2.2.2 _ _ (ν.atom_2 ℓ) (A.pl ℓ).rank_of_zero_is_zero
  rw [(A.pl ℓ).bilinear_form_at_zero, (A.pl ℓ).bilinear_form_at_zero, sub_zero, sub_zero] at this
  exact (le_abs_self _).trans this

theorem reweighted_distance_bound (ha : ∀ i, size ν c i ≤ a) (s : Finset (Fin B)) (hy : A.finite_step_range_condition y) :
    -d.deficiency_minus_weighted_log (color_indicator ν c s) y ≤ B * a * norm_from_origin y.shift_by_neg_mean := by
  have total : ∑ ℓ ∈ ν.supp, dist (ν.n ℓ) shift_admissible_point.o * Real.log ℓ ≤ B * a := by
    rw [← Finset.sum_fiberwise ν.supp c]
    exact (Finset.sum_le_card_nsmul .univ (size ν c) a fun i _ => ha i).trans_eq (by simp)
  have closure_set : ∑ ℓ ∈ ν.supp with c ℓ ∈ s, Real.log ℓ * (A.pl ℓ).b y (ν.n ℓ) ≤
      (∑ ℓ ∈ ν.supp, dist (ν.n ℓ) shift_admissible_point.o * Real.log ℓ) * norm_from_origin y.shift_by_neg_mean := by
    rw [Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum fun ℓ _ => ?_) (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) fun ℓ _ _ =>
        mul_nonneg (mul_nonneg dist_nonneg (log_prime_nonneg_energy_approximation_bounds ℓ)) (norm_nonneg_normed_cone_structure_2 _))
    have := mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((A.pl ℓ).busemann_b_abs_bound y (ν.n ℓ))) (log_prime_nonneg_energy_approximation_bounds ℓ)
    linarith
  have := mul_le_mul_of_nonneg_right total (norm_nonneg_normed_cone_structure_2 y.shift_by_neg_mean)
  rw [entropy_structure.deficiency_minus_weighted_log]
  simp only [color_indicator]
  linarith [d.depth_nonnegative hy]

theorem truncated_reweighting_expansion (Λ : ℝ) (i : Fin B) (y : A.M.F) :
    teichmuller_product d (color_indicator ν c .univ) Λ y - teichmuller_product d (color_indicator ν c (Finset.univ.erase i)) Λ y =
      ∑ ℓ ∈ ν.supp with c ℓ = i, Real.log ℓ * (A.pl ℓ).b y (ν.n ℓ) := by
  have := Finset.sum_filter_add_sum_filter_not ν.supp (fun ℓ => c ℓ = i)
    fun ℓ => Real.log ℓ * (A.pl ℓ).b y (ν.n ℓ)
  simp only [teichmuller_product, entropy_structure.deficiency_minus_weighted_log, color_indicator, Finset.mem_univ, Finset.filter_true, Finset.mem_erase, and_true, ne_eq]
  linarith

theorem truncated_reweighting_lipschitz (ha : ∀ i, size ν c i ≤ a) (Λ : ℝ) (i : Fin B) (y z : A.M.F) :
    (teichmuller_product d (color_indicator ν c .univ) Λ y - teichmuller_product d (color_indicator ν c (Finset.univ.erase i)) Λ y) -
      (teichmuller_product d (color_indicator ν c .univ) Λ z - teichmuller_product d (color_indicator ν c (Finset.univ.erase i)) Λ z) ≤ a * dist y.shift_by_neg_mean z.shift_by_neg_mean := by
  rw [truncated_reweighting_expansion, truncated_reweighting_expansion, ← Finset.sum_sub_distrib]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (ha i) dist_nonneg)
  rw [size, Finset.sum_mul]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  have := mul_le_mul_of_nonneg_left (bilinear_form_lipschitz_bound_energy_approximation_bounds_2 ν ℓ y z) (log_prime_nonneg_energy_approximation_bounds ℓ)
  linarith

theorem antitone_on_subsets {I J : Finset pair_index_type_entropy_decomposition_determinant} (h : I ⊆ J) : stab_u (setoid_ker_on_subset J) ≤ stab_u (setoid_ker_on_subset I) :=
  fun _ hg ω => funext fun n => congrFun (hg ω) ⟨n, h n.2⟩

theorem reweighted_functional_invariant_under_fixed {I : Fin B → Finset pair_index_type_entropy_decomposition_determinant} (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ stab_u (setoid_ker_on_subset (I (c ℓ))), h • ν.n ℓ = ν.n ℓ)
    (Λ : ℝ) (s : Finset (Fin B)) {g : mem_gauss_valuation_set pair_index_type_entropy_decomposition_determinant} (hg : g ∈ stab_u (setoid_ker_on_subset (s.biUnion I))) (hy : A.finite_step_range_condition y) :
    teichmuller_product d (color_indicator ν c s) Λ (A.toadmissible_structure_entropy_decomposition_determinant.map_scalar_mult g y) = teichmuller_product d (color_indicator ν c s) Λ y := by
  rw [teichmuller_product, teichmuller_product, invariant_under_move_energy_approximation_bounds, distance_invariant_under_fixed_action d _ (fun ℓ hℓ => ?_) hy]
  obtain ⟨mem, hs⟩ := Finset.mem_filter.1 hℓ
  exact fixed ℓ mem g (antitone_on_subsets (Finset.subset_biUnion_of_mem I hs) hg)

theorem inverse_bounded [NeZero B] {I : Fin B → Finset pair_index_type_entropy_decomposition_determinant} (hI : Pairwise fun i j => Disjoint (I i) (I j))
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ stab_u (setoid_ker_on_subset (I (c ℓ))), h • ν.n ℓ = ν.n ℓ) (ha : ∀ i, size ν c i ≤ a)
    {C δ Λ ε : ℝ} (hC : d.joint_deficiency_lower_bound C) (hδ : 0 < δ) (hΛ : 0 < Λ) (hε : 0 < ε) {r : ℕ} (hr : δ ≤ r * δ)
    (err : C * (r * δ) * Real.log (2 * (r * δ) / δ) / 2 + 3 / 2 * Λ * (r * δ) * δ ≤ ε)
    (hz : z ∈ data_structure_valuation_approximation_graph A δ (r * δ)) :
    ∃ t, t ^ 2 ≤ B * (2 * a / Λ + 8 * √(ε / Λ)) ^ 2 ∧ -d.deficiency_minus_weighted_log ν z ≤ Λ / 2 * norm_from_origin z.shift_by_neg_mean ^ 2 + ε + B * a * t := by
  have a0 : 0 ≤ a := (size_nonneg_energy_approximation_bounds ν c 0).trans (ha 0)
  have psi_le : ∀ s, ∀ y ∈ data_structure_valuation_approximation_graph A δ (r * δ), teichmuller_product d (color_indicator ν c s) Λ y ≤ B * a * norm_from_origin y.shift_by_neg_mean := fun s y hy =>
    (sub_le_self _ (by positivity)).trans (reweighted_distance_bound d ν c ha s hy.1)
  have extended_config_implies_main : ∀ s, midpoint_convexity_condition (data_structure_valuation_approximation_graph A δ (r * δ)) step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean Λ ε (teichmuller_product d (color_indicator ν c s) Λ) := fun s =>
    { bdd := ⟨B * a * (r * δ), Set.forall_mem_image.2 fun y hy => (psi_le s y hy).trans
        (mul_le_mul_of_nonneg_left (bounded_norm_le_radius (sub_unit_has_trivial_valuation A) (hδ.le.trans hr) hy.2) (by positivity))⟩
      mid := fun y hy z hz => by
        obtain ⟨u, hu, le⟩ := midpoint_energy_lower_bound d (color_indicator ν c s) hC hδ hΛ.le hr hy hz
        exact ⟨u, hu, by linarith⟩ }
  obtain ⟨y, hy, max, q, hq, of_target⟩ := main_approximation_bound_energy_approximation_bounds_2 (X := A.M.F) ⟨0, A.toadmissible_structure_entropy_decomposition_determinant.action_fixes_zero⟩ hI
    ⟨z, hz⟩ (fun g y hy => ⟨hy.1.map_scalar_mult g, preserves_under_move g hy.2⟩) commutes_with_move hΛ hε a0 extended_config_implies_main
    (fun s g hg y hy => reweighted_functional_invariant_under_fixed d ν c fixed Λ s hg hy.1) fun i y _ z _ => truncated_reweighting_lipschitz d ν c ha Λ i y z
  have small : norm_from_origin y.shift_by_neg_mean ≤ dist y.shift_by_neg_mean q := by
    have := step_function_structure_entropy_decomposition_determinant.proj_distance_le_distance (sub_unit_has_trivial_valuation A) y.shift_by_neg_mean q
    rwa [step_function_structure_entropy_decomposition_determinant.projection_idempotent_orthogonal_pair_lattice_steps (sub_unit_has_trivial_valuation A), A.invariant_element_is_zero q hq] at this
  refine ⟨norm_from_origin y.shift_by_neg_mean, (pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_2 _) small 2).trans (by simpa using of_target), ?_⟩
  have := (max z hz).trans (add_le_add (psi_le _ y hy) le_rfl)
  rw [reweight_univ_eq_nu, teichmuller_product] at this
  linarith

end partition_degree_bounds
end entropy_decomposition_determinant
