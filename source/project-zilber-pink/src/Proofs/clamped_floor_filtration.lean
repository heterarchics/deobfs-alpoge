module

public import Proofs.approx_pair_relation
public import Proofs.flat_representation_pairing

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
open matrix_step_filtration_foundations
open Set step_function_structure_entropy_decomposition_determinant.Flat

def clamped_floor (R : ℕ) (x : ℝ) : ℤ := ⌊max (-(R : ℝ)) (min R x)⌋

theorem floor_le_iff_2 {R : ℕ} {x : ℝ} {k : ℤ} :
    k ≤ clamped_floor R x ↔ (k : ℝ) ≤ -R ∨ (k : ℝ) ≤ R ∧ k ≤ x := by
  rw [clamped_floor, Int.le_floor, le_max_iff, le_min_iff]

theorem floor_mem_Icc (R : ℕ) (x : ℝ) : clamped_floor R x ∈ Finset.Icc (-(R : ℤ)) R := by
  refine Finset.mem_Icc.2 ⟨floor_le_iff_2.2 (.inl (by simp)), ?_⟩
  rw [clamped_floor, Int.floor_le_iff]
  push_cast
  exact (max_le (by linarith [R.cast_nonneg (α := ℝ)]) (min_le_left _ x)).trans_lt (lt_add_one _)

theorem clamped_floor_eq_floor {R : ℕ} {x : ℝ} (h : |x| ≤ R) : clamped_floor R x = ⌊x⌋ := by
  rw [clamped_floor, min_eq_right (abs_le.1 h).2, max_eq_right (abs_le.1 h).1]

theorem floor_measurable (R : ℕ) : Measurable fun x => (clamped_floor R x : ℝ) :=
  measurable_from_top.comp (measurable_const.max (measurable_const.min measurable_id)).floor

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
  [IsFiniteMeasure ν] {Φ : step_function_structure_entropy_decomposition_determinant.Flat (M.Sub Unit) ν} {f : Ω → ℝ}

theorem rep_floor_transform {x : M.F} (hx : Φ.Rep f x) (R : ℕ) :
    Φ.Rep (fun ω => clamped_floor R (f ω)) (trunc_id_of_bounded R x) := by
  have hm := (floor_measurable R).comp (Φ.measurable_coe_x hx)
  refine rep_from_measurable_l2 hm (.of_bound hm.aestronglyMeasurable R (ae_of_all _ fun ω => ?_)) fun a => ?_
  · rw [Real.norm_eq_abs]
    exact_mod_cast abs_le.2 (Finset.mem_Icc.1 (floor_mem_Icc R (f ω)))
  simp only [trunc_id_of_bounded, step_function_structure_entropy_decomposition_determinant.ceil_shift_step_eq, step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, zero_add, one_mul, sub_zero, div_one,
    NNReal.coe_natCast]
  split_ifs with h₁ h₂ <;> [refine Φ.flat_univ_represents_top.congr ?_; refine (flat_step_relation hx _).congr ?_;
    refine Φ.flat_empty_represents_bot.congr ?_] <;> ext <;> simp [*, ← Int.ceil_le, floor_le_iff_2]

structure filtration_pair (Φ : step_function_structure_entropy_decomposition_determinant.Flat (M.Sub Unit) ν) (c : matrix_step_filtration_foundations.pair_with_step_bound M) (μ : Ω → ℤ) : Prop where
  z : ∀ t : ℝ, Φ.set_indicator_representation {ω | t ≤ μ ω} (c.z.step t)
  z' : ∀ t : ℝ, Φ.set_indicator_representation {ω | t ≤ -μ ω} (c.z'.step t)

theorem approx_pair_structure_probabilistic_independence_bounds.compatible_structure_canonical_family {n n' : M.F} {κ : ℝ≥0} {θ : ℝ} {R : ℕ} {c : matrix_step_filtration_foundations.pair_with_step_bound M}
    (h : approx_pair_structure_probabilistic_independence_bounds n n' κ θ R c) (hn : Φ.Rep f n) (hn' : Φ.Rep (fun ω => -f ω) n') :
    filtration_pair Φ c fun ω => clamped_floor R (κ * f ω + θ) := by
  have hz : Φ.Rep (fun ω => clamped_floor R (κ * f ω + θ)) c.z := by
    rw [h.z]
    exact rep_floor_transform (step_function_structure_entropy_decomposition_determinant.Flat.translate_step (Φ.smul κ hn) θ) R
  obtain ⟨u, hu⟩ := Φ.ex (Φ.measurable_coe_x hz).neg (Φ.memLp hz).neg
  have hz' : c.z' = u := h.approx_pair_z_prime_unique (step_function_structure_entropy_decomposition_determinant.Flat.weight_inverse_exists hz hu) (step_function_structure_entropy_decomposition_determinant.Flat.transitive_via hn hn' hu)
  exact ⟨step_function_structure_entropy_decomposition_determinant.Flat.flat_step_relation hz, fun t => hz' ▸ step_function_structure_entropy_decomposition_determinant.Flat.flat_step_relation hu t⟩

variable {e c c' : matrix_step_filtration_foundations.pair_with_step_bound M} {μ φ ψ : Ω → ℤ}
theorem filtration_pair.span_power (h : filtration_pair Φ e μ) (m : ℤ) : Φ.set_indicator_representation {ω | μ ω = m} (span_power e m) := by
  refine ((h.z m).good_map_inter (h.z' (-m))).congr ?_
  ext
  simp [le_antisymm_iff, and_comm]

omit [IsFiniteMeasure ν] in
theorem filtration_pair.shift (h : filtration_pair Φ c φ) (k : ℤ) : filtration_pair Φ (approx_pair_shift_probabilistic_independence_bounds_3 c k) fun ω => φ ω + k := by
  refine ⟨fun t => (h.z _).congr ?_, fun t => (h.z' _).congr ?_⟩ <;>
    ext <;> simp only [mem_ofPred_eq] <;> push_cast <;> constructor <;> intro <;> linarith

private theorem step_compose_measure (he : filtration_pair Φ e μ) (hμ : ∀ ω, μ ω ∈ height_range_card e) {x : M.F} {xs : ℤ → M.F}
    (hx : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate e.z e.z' x) {t : ℝ} (eq : ∀ m, x.step t ⊓ span_power e m = (xs m).step t ⊓ span_power e m)
    {g : ℤ → Ω → ℝ} (hg : ∀ m, Φ.set_indicator_representation {ω | t ≤ g m ω} ((xs m).step t)) :
    Φ.set_indicator_representation {ω | t ≤ g (μ ω) ω} (x.step t) := by
  rw [characterized_submodule_decomposition (hx t), Finset.sup_congr rfl fun m _ => eq m]
  refine (set_indicator_representation.spanned_finset_sup _ fun m _ => (hg m).good_map_inter (he.span_power m)).congr ?_
  ext ω
  simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, exists_prop]
  exact ⟨fun ⟨m, _, h₁, h₂⟩ => h₂ ▸ h₁, fun h₁ => ⟨μ ω, hμ ω, h₁, rfl⟩⟩

theorem compatible_triple.compatible_structure_canonical_family {cs : ℤ → matrix_step_filtration_foundations.pair_with_step_bound M} (h : compatible_triple e c cs) (he : filtration_pair Φ e μ) (hμ : ∀ ω, μ ω ∈ height_range_card e)
    {φ : ℤ → Ω → ℤ} (hcs : ∀ m, filtration_pair Φ (cs m) (φ m)) : filtration_pair Φ c fun ω => φ (μ ω) ω :=
  ⟨fun t => step_compose_measure he hμ h.transitive_via.1 (fun m => (h.eq m t).1) fun m => (hcs m).z t,
    fun t => step_compose_measure he hμ h.transitive_via.2 (fun m => (h.eq m t).2) fun m => (hcs m).z' t⟩

theorem filtration_pair.step_approximation_bound [Infinite K] {Λ : chain_threshold_structure K} (h : filtration_pair Φ c φ) (h' : filtration_pair Φ c' ψ) {B : Set Ω}
    (hB : MeasurableSet B) (eq : ∀ ω ∉ B, φ ω = ψ ω) (ξ : martingale_type_via_monotone_linear_growth Λ M) (j : ℕ) (s : OnePoint K)
    (a : ℝ) : valued_lattice.D1_lt_d ((ξ.proj_map_x j s c).step a) ((ξ.proj_map_x j s c').step a) ≤ 4 * ν.real B := by
  obtain ⟨S, hS⟩ := Φ.flat_relation_exists hB.compl
  obtain ⟨T, hT⟩ := Φ.flat_relation_exists hB
  have hT' : Φ.set_indicator_representation Bᶜᶜ T := hT.congr (compl_compl B).symm
  have off : ∀ {t : ℝ} {u v : Ω → ℝ} {U V}, Φ.set_indicator_representation {ω | t ≤ u ω} U → Φ.set_indicator_representation {ω | t ≤ v ω} V →
      (∀ ω ∉ B, u ω = v ω) → U ⊓ S = V ⊓ S := fun hU hV huv =>
    (hU.good_map_inter hS).lift_ae_eq_implies_eq ((hV.good_map_inter hS).congr (by ext ω; simp +contextual [huv ω]))
  refine (ξ.step_distance_bound_by_compl j s c c' (hS.is_compl hT') (fun a => ?_) (fun a => ?_) a).trans_eq ?_
  · exact ⟨hS.split hT' (h.z a), hS.split hT' (h.z' a), hS.split hT' (h'.z a),
      hS.split hT' (h'.z' a)⟩
  · exact ⟨off (h.z a) (h'.z a) fun ω hω => by simp [eq ω hω],
      off (h.z' a) (h'.z' a) fun ω hω => by simp [eq ω hω]⟩
  · rw [← finite_strict_complete_distance.val_unfold, hT.val_eq_real]

end entropy_decomposition_determinant.probabilistic_independence_bounds
