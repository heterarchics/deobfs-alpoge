module

public import Proofs.stable_submodule_filtration

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.submodule_filtration_floor_decomposition
open normed_smul_metric_space matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {I : Type} [Fintype I]

def extract_lattice_config (Q θ : ℝ) : Set ℝ := {t | ∃ v : ℤ, Q * t + θ = v}
theorem irrational_set_intersection_finite {Q : ℝ} (hQ : 0 < Q) (θ a b : ℝ) : (extract_lattice_config Q θ ∩ Set.Icc a b).Finite := by
  refine ((Finset.Icc ⌊Q * a + θ⌋ ⌈Q * b + θ⌉).finite_toSet.image
    fun v : ℤ => ((v : ℝ) - θ) / Q).subset
    fun t ⟨⟨v, boolean_component_weight⟩, ha, hb⟩ => ⟨v, ?_, by rw [div_eq_iff hQ.ne']; linarith⟩
  simp only [Finset.coe_Icc, Set.mem_Icc, Int.floor_le_iff, Int.le_ceil_iff]
  constructor <;> nlinarith

theorem exists_small_step_sum_bound (y : M.F) (G : Finset ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, δ ≤ 1 ∧ ∑ t ∈ G, (val (y.step (t - δ)) - val (y.step t)) ≤ η := by
  have lim := tendsto_finsetSum G fun t _ => ((step_function_structure_entropy_decomposition_determinant.step_val_left_continuous_dual_step_coupling_integrals y t).comp
    (tendsto_nhdsWithin_iff.2 ⟨by
      simpa using ((continuous_sub_left t).tendsto 0).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall (s := Set.Ioi 0) fun δ hδ =>
        show t - δ < t by linarith [Set.mem_Ioi.1 hδ]⟩)).sub_const (val (y.step t))
  simp only [sub_self, Finset.sum_const_zero] at lim
  obtain ⟨δ, ⟨h₁, h₂⟩, h₃⟩ :=
    ((eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (Iic_mem_nhds one_pos))).and
    (lim.eventually (ge_mem_nhds hη))).exists
  exact ⟨δ, h₁, h₂, h₃⟩

theorem orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.measure_subadditivity_over_finset (F : orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition M I) {J : Type} (G : Finset J) (A : J → Set I) :
    val (F.E {k | ∃ t ∈ G, k ∈ A t}) ≤ ∑ t ∈ G, val (F.E (A t)) := by
  classical
  induction G using Finset.induction_on with
  | empty => simp [F.E_empty_eq_bot, valued_complete_lattice.val_bot]
  | insert a s ha ih =>
    have e : {k | ∃ t ∈ insert a s, k ∈ A t} = A a ∪ {k | ∃ t ∈ s, k ∈ A t} := by ext k; simp
    rw [Finset.sum_insert ha, e]
    exact (F.val_union_subadditive_central_idempotent_projection_3 _ _).trans (add_le_add le_rfl ih)

def well_formed_decomposition_data.congr_ae_exp {e : matrix_step_filtration_foundations.pair_with_step_bound M} {α α' : M.F} {ϱ : ℕ} {Γ : Set ℝ} (C : well_formed_decomposition_data e α α' ϱ Γ I)
    (Γ₀ : Set ℝ) (δ : ℝ) : Set I := {k | ∃ t ∈ Γ₀, t - δ ≤ C.a k ∧ C.a k < t}
theorem exists_phi_range_eq (α α' : M.F) (ϱ : ℕ) {Γ₀ : Set ℝ}
    (h₀ : (Γ₀ ∩ Set.Icc (-ϱ : ℝ) (ϱ + 1)).Finite) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ (e : matrix_step_filtration_foundations.pair_with_step_bound M) (Γ : Set ℝ) (I : Type) [Fintype I] (C : well_formed_decomposition_data e α α' ϱ Γ I),
      Γ₀ ⊆ Γ → val (C.E (C.congr_ae_exp Γ₀ δ)) ≤ η := by
  obtain ⟨δ, hδ, hδ₁, hsum⟩ := exists_small_step_sum_bound (α.is_rat_trunc ϱ) h₀.toFinset hη
  refine ⟨δ, hδ, fun e Γ I _ C hΓ => ?_⟩
  refine le_trans (valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 (orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.E_monotone ?_)) ((C.measure_subadditivity_over_finset h₀.toFinset
    fun t => {l | t - δ ≤ C.a l} ∩ {l | t ≤ C.a l}ᶜ).trans
      (le_trans (Finset.sum_le_sum fun t ht => ?_) hsum))
  · rintro k ⟨t, ht, h₁, h₂⟩
    exact ⟨t, h₀.mem_toFinset.2 ⟨ht, by linarith [(C.action_closes_on_set k).1], by linarith [(C.action_closes_on_set k).2]⟩,
      h₁, not_le.2 h₂⟩
  rw [C.val_complement_subtraction (A := {l | t - δ ≤ C.a l}) (B := {l | t ≤ C.a l}) fun l (hl : t ≤ C.a l) =>
    show t - δ ≤ C.a l by linarith, C.good t (hΓ (h₀.mem_toFinset.1 ht).1)]
  linarith [valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 (C.le (t - δ))]

variable {p : ℕ} [Fact p.Prime] {α α' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair α α')
theorem prime_pow_nonneg (p : ℕ) [Fact p.Prime] (j : ℕ) : (0 : ℝ) < p ^ j :=
  pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) j

theorem step_composition_identity_submodule_filtration_floor_decomposition_3 (j : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (ϱ : ℕ) (u : ℤ) :
    (choose_valuation_data p h j θ ϱ).z.step u = (α.is_rat_trunc ϱ).step ((u - θ) / p ^ j) := by
  have hp := prime_pow_nonneg p j
  have e : ⌈(u : ℝ) - θ⌉ = u := Int.ceil_eq_iff.2 ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  have key : ∀ m : ℤ, ((u : ℝ) - θ ≤ m ↔ (u : ℝ) ≤ m) := fun m => by
    rw [← Int.ceil_le, e, Int.cast_le]
  have c₁ := key (-(ϱ * p ^ j : ℕ))
  have c₂ := key (ϱ * p ^ j : ℕ)
  push_cast at c₁ c₂
  rw [z_component_projection, trunc_id_of_bounded, step_function_structure_entropy_decomposition_determinant.ceil_shift_step_eq, step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate,
    step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))]
  simp only [zero_add, one_mul, sub_zero, div_one, Int.ceil_intCast, NNReal.coe_pow,
    NNReal.coe_natCast, NNReal.coe_mul, Nat.cast_mul, Nat.cast_pow, div_le_iff₀ hp, neg_mul, c₁, c₂]

namespace well_formed_decomposition_data
variable {e : matrix_step_filtration_foundations.pair_with_step_bound M} {ϱ : ℕ} {Γ : Set ℝ} (C : well_formed_decomposition_data e α α' ϱ Γ I)
theorem floor_partition_property_filtration_floor_partition_transfer_3 (h₁ : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate e.z e.z' α) (h₂ : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate e.z e.z' α') (j : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hΓ : extract_lattice_config (p ^ j) θ ⊆ Γ) :
    C.homogeneous_eval_membership_relation (choose_valuation_data p h j θ ϱ) fun k => ⌊p ^ j * C.a k + θ⌋ := by
  have hp := prime_pow_nonneg p j
  refine C.toorthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.filtration_of_chain_data (fun n => ?_) fun b A =>
    C.u_range_countable _ (both_components_related h j θ ϱ e.top_relation h₁ h₂).2 (z_components_satisfy_approximation h j θ ϱ).2 b A
  have hs : ((n : ℝ) - θ) / p ^ j ∈ Γ := hΓ ⟨n, by field_simp; ring⟩
  rw [step_composition_identity_submodule_filtration_floor_decomposition_3 h j hθ ϱ n, ← C.good _ hs]
  congr 1; ext k
  simp only [Set.mem_ofPred_eq, Int.le_floor, div_le_iff₀ hp]
  constructor <;> intro <;> linarith

theorem phi_from_scaled {S : M.Sub Unit} (hS : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level e.z e.z' S) : C.weight_function_bounds C.m S :=
  fun n w hw => stable_iff_mem_forall.1 (stable_iff_map_le.2 (C.transitive_via n S hS)) w hw

theorem limit_partition_transfer {c : matrix_step_filtration_foundations.pair_with_step_bound M} {cs : ℤ → matrix_step_filtration_foundations.pair_with_step_bound M} (hc : compatible_triple e c cs) {f : ℤ → I → ℤ}
    (hf : ∀ k, C.homogeneous_eval_membership_relation (cs (C.m k)) (f (C.m k))) : C.homogeneous_eval_membership_relation c fun k => f (C.m k) k := fun a => by
  constructor
  · refine C.eq_union_by_fiber (C.phi_from_scaled (hc.transitive_via.1 a)) (A := fun n => {k | a ≤ f n k}) fun k => ?_
    rw [C.graded_piece_eq_inf_map k, (hc.eq (C.m k) a).1, ((hf k) a).1]
  · refine C.eq_union_by_fiber (C.phi_from_scaled (hc.transitive_via.2 a)) (A := fun n => {k | a ≤ -f n k}) fun k => ?_
    rw [C.graded_piece_eq_inf_map k, (hc.eq (C.m k) a).2, ((hf k) a).2]

end well_formed_decomposition_data

def slice_function (r : ℕ) (θ b : ℝ) : ℤ := min ⌊r * Int.fract b + θ⌋ (r - 1)
theorem floor_linear_decomposition (r : ℕ) (θ b : ℝ) : ⌊r * b + θ⌋ = r * ⌊b⌋ + ⌊r * Int.fract b + θ⌋ := by
  have e : (r : ℝ) * b + θ = ((r * ⌊b⌋ : ℤ) : ℝ) + (r * Int.fract b + θ) := by
    rw [← Int.self_sub_floor]; push_cast; ring
  rw [e, Int.floor_intCast_add]

theorem range_submodule_filtration_floor_decomposition {r : ℕ} (hr : 0 < r) {θ : ℝ} (hθ : 0 ≤ θ) (b : ℝ) :
    0 ≤ slice_function r θ b ∧ slice_function r θ b < r := by
  have := Int.floor_nonneg.2 (add_nonneg (mul_nonneg r.cast_nonneg (Int.fract_nonneg b)) hθ)
  unfold slice_function; omega

theorem floor_eq {r : ℕ} {θ b : ℝ} (h : r * Int.fract b + θ < r) :
    ⌊r * b + θ⌋ = r * ⌊b⌋ + slice_function r θ b := by
  rw [floor_linear_decomposition, slice_function,
    min_eq_left (Int.le_sub_one_of_lt (Int.floor_lt.2 (by exact_mod_cast h)))]

theorem floor_zero_shift_identity {r : ℕ} (hr : 0 < r) (b : ℝ) : ⌊r * b + 0⌋ = r * ⌊b⌋ + slice_function r 0 b :=
  floor_eq (by simpa using mul_lt_of_lt_one_right (Nat.cast_pos.2 hr) (Int.fract_lt_one b))

theorem strict_order_implies_rational_point {r : ℕ} (hr : 0 < r) {θ b b' : ℝ} (h : slice_function r θ b < slice_function r θ b') :
    ∃ s, Int.fract b < s ∧ s ≤ Int.fract b' ∧ ∃ v : ℤ, r * s + θ = v := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have h₁ : slice_function r θ b = ⌊(r : ℝ) * Int.fract b + θ⌋ := by
    have := min_le_right ⌊(r : ℝ) * Int.fract b' + θ⌋ (r - 1); unfold slice_function at *; omega
  have h₂ : ((slice_function r θ b + 1 : ℤ) : ℝ) ≤ r * Int.fract b' + θ :=
    (Int.cast_le.2 (h.trans_le (min_le_left _ _))).trans (Int.floor_le _)
  refine ⟨(slice_function r θ b + 1 - θ) / r, ?_, ?_, slice_function r θ b + 1, ?_⟩
  · rw [lt_div_iff₀ hr', h₁]; linarith [Int.lt_floor_add_one ((r : ℝ) * Int.fract b + θ)]
  · rw [div_le_iff₀ hr']; push_cast at h₂; linarith
  · field_simp; push_cast; ring

theorem fractional_part_reverse_bound {r : ℕ} (hr : 0 < r) {θ b b' : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (h : slice_function r θ b' ≤ slice_function r θ b) : Int.fract b' - 2 / r ≤ Int.fract b := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have h₁ : (slice_function r θ b : ℝ) ≤ r * Int.fract b + θ :=
    (Int.cast_le.2 (min_le_left _ _)).trans (Int.floor_le _)
  have h₂ : (r : ℝ) * Int.fract b' + θ - 2 < slice_function r θ b' := by
    rcases min_cases ⌊(r : ℝ) * Int.fract b' + θ⌋ ((r : ℤ) - 1) with ⟨e, -⟩ | ⟨e, -⟩ <;>
      rw [slice_function, e]
    · linarith [Int.sub_one_lt_floor ((r : ℝ) * Int.fract b' + θ)]
    · push_cast; linarith [mul_lt_mul_of_pos_left (Int.fract_lt_one b') hr', hθ.2]
  refine le_of_mul_le_mul_left ?_ hr'
  rw [mul_sub, mul_div_cancel₀ _ hr'.ne']
  linarith [(Int.cast_le (R := ℝ)).2 h]

namespace well_formed_decomposition_data
variable {e : matrix_step_filtration_foundations.pair_with_step_bound M} {ϱ : ℕ} {Γ Γ₀ : Set ℝ} (C : well_formed_decomposition_data e α α' ϱ Γ I) {N : ℝ} {δ : ℝ}
theorem frac_bound_implies_membership (hN : 1 ≤ N) (hδ : 0 ≤ δ) {k : I} {s : ℝ} (h₁ : Int.fract (N * C.a k) < s)
    (h₂ : s - δ ≤ Int.fract (N * C.a k)) (h₃ : (⌊N * C.a k⌋ + s) / N ∈ Γ₀) : k ∈ C.congr_ae_exp Γ₀ δ := by
  have hN₀ : (0 : ℝ) < N := by linarith
  have e := Int.floor_add_fract (N * C.a k)
  refine ⟨_, h₃, ?_, ?_⟩
  · rw [sub_le_iff_le_add, div_le_iff₀ hN₀]
    nlinarith [mul_nonneg hδ (sub_nonneg.2 hN)]
  · rw [lt_div_iff₀ hN₀]; linarith

theorem floor_function_monotone_transfer (hN : 1 ≤ N) {r r' : ℕ} (hr : 0 < r) (hr' : 0 < r') {θ θ' : ℤ → ℝ}
    (h_theta_2 : ∀ m, θ' m ∈ Set.Ico (0 : ℝ) 1) (hΓ : ∀ k, extract_lattice_config (N * r) (θ (C.m k)) ⊆ Γ₀)
    (hδ : 2 / (r' : ℝ) ≤ δ) :
    ∀ k ∉ C.congr_ae_exp Γ₀ δ, ∀ l, C.m l = C.m k →
      slice_function r' (θ' (C.m l)) (N * C.a l) ≤ slice_function r' (θ' (C.m k)) (N * C.a k) →
      slice_function r (θ (C.m l)) (N * C.a l) ≤ slice_function r (θ (C.m k)) (N * C.a k) := by
  intro k hk l hl h'
  rw [hl] at h' ⊢
  refine le_of_not_gt fun hlt => ?_
  obtain ⟨s, hs₁, hs₂, v, boolean_component_weight⟩ := strict_order_implies_rational_point hr hlt
  have hN₀ : N ≠ 0 := by linarith
  refine hk (C.frac_bound_implies_membership hN (le_trans (by positivity) hδ) hs₁
    (by linarith [fractional_part_reverse_bound hr' (h_theta_2 (C.m k)) h']) (hΓ k ⟨r * ⌊N * C.a k⌋ + v, ?_⟩))
  push_cast; rw [← boolean_component_weight]; field_simp; ring

theorem floor_decomposition_outside_dense (hN : 1 ≤ N) {r : ℕ} (hr : 0 < r) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hΓ : extract_lattice_config N 0 ⊆ Γ₀) (hδ : 2 / (r : ℝ) ≤ δ) {k : I} (hk : k ∉ C.congr_ae_exp Γ₀ δ) :
    ⌊r * (N * C.a k) + θ⌋ = r * ⌊N * C.a k⌋ + slice_function r θ (N * C.a k) := by
  have hr₀ : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have hN₀ : N ≠ 0 := by linarith
  refine floor_eq (not_le.1 fun h' => hk (C.frac_bound_implies_membership hN (le_trans (by positivity) hδ)
    (Int.fract_lt_one _) ?_ (hΓ ⟨⌊N * C.a k⌋ + 1, ?_⟩)))
  · nlinarith [hθ.2, mul_div_cancel₀ (2 : ℝ) hr₀.ne']
  · push_cast; field_simp; ring

theorem floor_power_bound_filtration_floor_partition_transfer (f : ℕ) (k : I) : |⌊(p : ℝ) ^ f * C.a k⌋| ≤ (ϱ * p ^ f : ℕ) := by
  obtain ⟨m₁, m₂⟩ := C.action_closes_on_set k; have hp := prime_pow_nonneg p f
  refine abs_le.2 ⟨Int.le_floor.2 ?_, Int.floor_le_iff.2 ?_⟩ <;> push_cast <;> nlinarith

theorem digit_expansion_membership (h₁ : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate e.z e.z' α) (h₂ : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate e.z e.z' α') (f i : ℕ)
    (hΓ : extract_lattice_config (p ^ (f + i)) 0 ⊆ Γ) : C.homogeneous_eval_membership_relation (choose_valuation_data p h (f + i) 0 ϱ) fun k =>
      (p ^ i : ℕ) * ⌊(p : ℝ) ^ f * C.a k⌋ + slice_function (p ^ i) 0 (p ^ f * C.a k) := by
  convert C.floor_partition_property_filtration_floor_partition_transfer_3 h h₁ h₂ (f + i) (Set.left_mem_Ico.2 (one_pos (α := ℝ))) hΓ using 2 with k
  rw [← floor_zero_shift_identity (pow_pos (Fact.out : p.Prime).pos i)]; push_cast; ring_nf

end well_formed_decomposition_data
theorem prime_power_reciprocal_tends_zero (p : ℕ) [Fact p.Prime] {δ : ℝ} (hδ : 0 < δ) :
    ∃ i₀, ∀ i ≥ i₀, 2 / ((p ^ i : ℕ) : ℝ) ≤ δ := by
  obtain ⟨i₀, hi₀⟩ := exists_nat_ge (2 / δ)
  refine ⟨i₀, fun i hi => ?_⟩
  have : (i₀ : ℝ) < (p ^ i : ℕ) := by
    exact_mod_cast hi.trans_lt (Nat.lt_pow_self (Fact.out : p.Prime).one_lt)
  rw [div_le_iff₀ hδ] at hi₀
  rw [div_le_iff₀ (by linarith [i₀.cast_nonneg (α := ℝ)])]; nlinarith

theorem set_inclusion_under_power_submodule_filtration_floor_decomposition_3 (p f i : ℕ) : extract_lattice_config (p ^ f) 0 ⊆ extract_lattice_config (p ^ (f + i)) 0 := by
  rintro t ⟨v, boolean_component_weight⟩
  exact ⟨p ^ i * v, by push_cast; rw [← boolean_component_weight, pow_add]; ring⟩

end entropy_decomposition_determinant.probabilistic_independence_bounds.submodule_filtration_floor_decomposition
