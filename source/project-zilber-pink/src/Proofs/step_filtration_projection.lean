module
public import Proofs.matrix_submodule_dim_bound
public import Proofs.submodule_invariant_endomorphism

@[expose] public section

open scoped BigOperators NNReal
noncomputable section
namespace entropy_decomposition_determinant.matrix_step_filtration_foundations
namespace step_filtration_projection
open matroid_structure_entropy_decomposition_determinant_4.Sub finite_strict_complete_distance normed_smul_metric_space
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (c : pair_with_step_bound M)

def step_intersection (m : ℤ) : M.Sub Unit := c.z.step m ⊓ c.z'.step (-m)

structure projection_structure_step_filtration_projection (m : ℤ) (π : Module.End K M.W) : Prop where
  mem : ∀ w, (fun _ => π w) ∈ (step_intersection c m).1
  fix : ∀ w, (fun _ => w) ∈ (step_intersection c m).1 → π w = w
  sub : ∀ w, (fun _ => w) ∈ (c.z.step m).1 → (fun _ => w - π w) ∈ (c.z.step (m + 1)).1
  zero : ∀ w, (fun _ => w) ∈ (c.z.step (m + 1)).1 → π w = 0
  keep : ∀ S : M.Sub Unit, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level c.z c.z' S → ∀ w, (fun _ => w) ∈ S.1 → (fun _ => π w) ∈ S.1

private theorem choose_projection_idempotent (m : ℤ) (w : M.W) :
    (c.idempotent_step_decomposition.choose m).1 ((c.idempotent_step_decomposition.choose m).1 w) = (c.idempotent_step_decomposition.choose m).1 w :=
  LinearMap.congr_fun (congrArg Subtype.val (c.idempotent_step_decomposition.choose_spec.1 m)) w

private theorem choose_sum_decomposition (w : M.W) : ∑ l ∈ Finset.Icc (-(c.R : ℤ)) c.R, (c.idempotent_step_decomposition.choose l).1 w = w := by
  simpa using LinearMap.congr_fun (congrArg Subtype.val c.idempotent_step_decomposition.choose_spec.2.2.1) w

private theorem e_zero_is_one {l m : ℤ} (h : l ≠ m) (w : M.W) :
    (c.idempotent_step_decomposition.choose l).1 ((c.idempotent_step_decomposition.choose m).1 w) = 0 :=
  LinearMap.congr_fun (congrArg Subtype.val (c.idempotent_step_decomposition.choose_spec.2.1 l m h)) w

private theorem choose_vanishes_outside_support {P : ℤ → Prop} {l : ℤ} (hl : ¬ P l) {w : M.W} (h : (fun _ => w) ∈
    (⨆ i, ⨆ (_ : P i), matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism (c.idempotent_step_decomposition.choose i) (⊤ : M.Sub Unit)).1) :
    (c.idempotent_step_decomposition.choose l).1 w = 0 := by
  have hle : (⨆ i, ⨆ (_ : P i), matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism (c.idempotent_step_decomposition.choose i) (⊤ : M.Sub Unit)) ≤
      matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_by_endomorphism (c.idempotent_step_decomposition.choose l) ⊥ := iSup₂_le fun i hi => (matroid_structure_entropy_decomposition_determinant_4.Sub.gc_map_comap_algEndo _).le_iff_le.1 (by
    rw [← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism_mul, c.idempotent_step_decomposition.choose_spec.2.1 l i (fun e => hl (e ▸ hi)), matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism_zero])
  exact congrFun (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_bot_iff_x.1 (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_comap_algEndo.1 (hle h))) ()

private theorem step_membership_below (m : ℤ) (w : M.W) :
    (fun _ => w) ∈ (c.z.step m).1 ↔ ∀ l < m, (c.idempotent_step_decomposition.choose l).1 w = 0 := by
  rw [c.idempotent_step_decomposition.choose_spec.2.2.2.2.1 m]
  refine ⟨fun h l hl => choose_vanishes_outside_support c (P := fun i => i ≥ m) (not_le.2 hl) h, fun h => ?_⟩
  rw [show (fun _ : Unit => w) = ∑ l ∈ Finset.Icc (-(c.R : ℤ)) c.R, fun _ => (c.idempotent_step_decomposition.choose l).1 w by
    funext; simp [Finset.sum_apply, choose_sum_decomposition]]
  refine Submodule.sum_mem _ fun l _ => ?_
  by_cases hl : l < m
  · simp only [h l hl]; exact Submodule.zero_mem _
  · exact (le_iSup₂ (f := fun i (_ : i ≥ m) => matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism (c.idempotent_step_decomposition.choose i) (⊤ : M.Sub Unit)) l
      (not_lt.1 hl)) ⟨fun _ => w, trivial, rfl⟩

private theorem step_membership_up_to (m : ℤ) (w : M.W) :
    (fun _ => w) ∈ (c.z.step ((m : ℝ) + 1)).1 ↔ ∀ l ≤ m, (c.idempotent_step_decomposition.choose l).1 w = 0 := by
  simpa only [Int.cast_add, Int.cast_one, Int.lt_add_one_iff] using step_membership_below c (m + 1) w

private theorem choose_l_vanishes_beyond_step {m : ℤ} {w : M.W} (h : (fun _ => w) ∈ (c.z'.step (-m)).1) {l : ℤ} (hl : m < l) :
    (c.idempotent_step_decomposition.choose l).1 w = 0 :=
  choose_vanishes_outside_support c (P := fun i => i ≤ m) (not_le.2 hl) (c.idempotent_step_decomposition.choose_spec.2.2.2.2.2.1 m ▸ h)

private theorem sub_def_as_top_of_choose (m : ℤ) : step_intersection c m = matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism (c.idempotent_step_decomposition.choose m) ⊤ :=
  (c.idempotent_step_decomposition.choose_spec.2.2.2.1 m).symm

theorem exists_pi_witness (m : ℤ) : ∃ π, projection_structure_step_filtration_projection c m π := by
  refine ⟨(c.idempotent_step_decomposition.choose m).1, fun w => sub_def_as_top_of_choose c m ▸ ⟨fun _ => w, trivial, rfl⟩, fun w hw => ?_,
    fun w hw => (step_membership_up_to c m _).2 fun l hl => ?_, fun w hw => (step_membership_up_to c m w).1 hw m le_rfl,
    fun S hS w hw => (c.idempotent_step_decomposition.choose_spec.2.2.2.2.2.2 S).1 hS m ⟨_, hw, rfl⟩⟩
  · obtain ⟨v, -, boolean_component_weight⟩ := (sub_def_as_top_of_choose c m ▸ hw : (fun _ => w) ∈ (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism _ ⊤).1)
    rw [← congrFun boolean_component_weight ()]
    exact choose_projection_idempotent c m (v ())
  · rcases hl.lt_or_eq with hl | rfl
    · rw [map_sub, (step_membership_below c m w).1 hw l hl, e_zero_is_one c hl.ne, sub_zero]
    · rw [map_sub, choose_projection_idempotent, sub_self]

theorem step_intersect_sub_is_bot (m : ℤ) : c.z.step (m + 1) ⊓ step_intersection c m = ⊥ := by
  refine eq_bot_iff.2 fun v boolean_component_weight => (Submodule.mem_bot K).2 (funext fun u => ?_)
  obtain ⟨h₁, -, h₂⟩ := boolean_component_weight
  rw [show v = fun _ => v u from funext fun _ => rfl] at h₁ h₂
  rw [← choose_sum_decomposition c (v u)]
  exact Finset.sum_eq_zero fun l _ => (le_or_gt l m).elim ((step_membership_up_to c m _).1 h₁ l) (choose_l_vanishes_beyond_step c h₂)

theorem sub_is_bot_below_neg_R {m : ℤ} (h : m < -c.R) : step_intersection c m = ⊥ := by
  have h0 : c.idempotent_step_decomposition.choose m = 0 := by
    calc c.idempotent_step_decomposition.choose m = c.idempotent_step_decomposition.choose m * ∑ l ∈ Finset.Icc (-(c.R : ℤ)) c.R,
        c.idempotent_step_decomposition.choose l := by rw [c.idempotent_step_decomposition.choose_spec.2.2.1, mul_one]
      _ = 0 := by
        rw [Finset.mul_sum]
        exact Finset.sum_eq_zero fun l hl =>
          c.idempotent_step_decomposition.choose_spec.2.1 m l (by have := (Finset.mem_Icc.1 hl).1; omega)
  rw [sub_def_as_top_of_choose, h0, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism_zero]

theorem sum_rank_bound_by_sub {T : M.Sub Unit} {Y : ℕ → M.Sub Unit} (N : ℕ) (hT : ∀ i < N, Y i ≤ T)
    (hY : ∀ i, Y i ≤ step_intersection c (c.R - i)) : ∑ i ∈ Finset.range N, theta_log_map (Y i) ≤ theta_log_map T := by
  have h_snd_eq_zero : ∀ n i, i < n → Y i ≤ c.z.step ((c.R - n : ℤ) + 1) := fun n i hi =>
    (hY i).trans (inf_le_left.trans (c.z.anti (by
      push_cast; linarith [(by exact_mod_cast hi : (i : ℝ) + 1 ≤ n)])))
  have hsum : ∀ n, theta_log_map ((Finset.range n).sup Y) = ∑ i ∈ Finset.range n, theta_log_map (Y i) := by
    intro n
    induction n with
    | zero => simp [rank_bot_zero]
    | succ n ih =>
      have hd : Y n ⊓ (Finset.range n).sup Y = ⊥ := by
        refine eq_bot_iff.2 ((inf_le_inf (hY n) (Finset.sup_le fun i hi =>
          h_snd_eq_zero n i (Finset.mem_range.1 hi))).trans ?_)
        rw [inf_comm]
        exact (step_intersect_sub_is_bot c (c.R - n)).le
      have h := rank_modular_law_matroid_filtration_valuation (Y n) ((Finset.range n).sup Y)
      rw [hd, rank_bot_zero] at h
      rw [Finset.sum_range_succ, Finset.range_add_one, Finset.sup_insert, ← ih]; linarith
  rw [← hsum]
  exact rank_monotone_in_naturals (Finset.sup_le fun i hi => hT i (Finset.mem_range.1 hi))

theorem step_inf_bound_by_smul_shift {x : M.F} {R q : ℕ} (hx : is_step_function_matrix_step_filtration_foundations x R) (hq : q ≠ 0) (m a : ℤ) :
    step_intersection c m ⊓ x.step a ≤ (x ⊞₂ (q : ℝ≥0) • c.z').step (a - q * m : ℤ) := by
  have hq' : ((q : ℝ≥0)) ≠ 0 := by exact_mod_cast hq
  rw [is_step_function_matrix_step_filtration_foundations.add_step_in_D hx (c.pair_snd_has_int_bound.smul q)]
  refine le_trans ?_ (le_iSup _ a)
  refine le_inf inf_le_right (inf_le_left.trans (inf_le_right.trans (le_of_eq ?_)))
  rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply hq']
  congr 1; push_cast; field_simp; ring

theorem trunc_cast_identity {q e : ℕ} (x : Fin e → M.W) (i : Fin q) :
    multiplicative_action_instance M.W (trunc K q e) x i = if h : (i : ℕ) < e then x ⟨i, h⟩ else 0 := by
  rw [mulVec_apply_x]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i, h⟩ (fun j _ hj => ?_) (by simp)]
    · simp [trunc]
    · simp [trunc, show (i : ℕ) ≠ j from fun e => hj (Fin.ext e.symm)]
  · exact Finset.sum_eq_zero fun j _ => by simp [trunc, show (i : ℕ) ≠ j by omega]

theorem projection_structure_step_filtration_projection.basis_membership_via_pi {𝔟 : integral_element_structure M} {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {e : ℕ} {κ : Fin e → M.W}
    (hκ : multiplicative_action_instance M.W (left_J_negation g e) κ ∈ (𝔟.b e).1) {i : Fin e}
    (h : ∀ i' : Fin e, (fun _ => κ i') ∈ (c.z.step (c.R - i' + if (i' : ℕ) < i then 1 else 0)).1)
    {π} (hπ : projection_structure_step_filtration_projection c (c.R - i) π) : (fun _ => π (κ i)) ∈ (𝔟.proj_map_x g c).1 := by
  by_cases hi : (i : ℕ) ≤ 2 * c.R
  · have hc : (((c.R : ℤ) - (i : ℕ) : ℤ) : ℝ) = (c.R : ℝ) - (i : ℕ) := by push_cast; ring
    have inv_nonneg_2 : (fun _ => κ i) ∈ (c.z.step (((c.R : ℤ) - (i : ℕ) : ℤ) : ℝ)).1 := by
      rw [hc]; simpa using h i
    have hlead : (fun _ => κ i) ∈ ((𝔟.cons_vector g (2 * c.R + 1) ⊓ singletons_iInf fun i' : Fin (2 * c.R + 1) =>
        c.z.step (c.R - i' + if (i' : ℕ) < (i : ℕ) then 1 else 0)).map (submodule_finite_support_basis K _ i)).1 := by
      refine ⟨multiplicative_action_instance M.W (trunc K (2 * c.R + 1) e) κ, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
      · exact (le_iSup (fun e' => ((𝔟.b e').preimage_2 (left_J_negation g e')).map (trunc K (2 * c.R + 1) e')) e)
          ⟨κ, hκ, rfl⟩
      · refine (pi_mem_iff_forall _ _).2 fun i' => ?_
        rw [trunc_cast_identity]
        by_cases h' : (i' : ℕ) < e <;> simp only [h', ↓reduceDIte]
        exacts [h ⟨i', h'⟩, Submodule.zero_mem _]
      · funext u
        rw [mulVec_apply_x, Finset.sum_eq_single ⟨i, by omega⟩ (fun j _ hj => ?_) (by simp)]
        · simp [submodule_finite_support_basis, trunc_cast_identity]
        · simp [submodule_finite_support_basis, show (j : ℕ) ≠ i from fun e => hj (Fin.ext e)]
    have hcell : (fun _ => π (κ i)) ∈ (𝔟.div_nat_map g c.z c.R i).1 := by
      rw [← sub_sub_cancel (fun _ : Unit => κ i) (fun _ => π (κ i))]
      refine Submodule.sub_mem _ (Submodule.mem_sup_left hlead) (Submodule.mem_sup_right ?_)
      rw [← hc]; exact hπ.sub (κ i) inv_nonneg_2
    have h_le_two_s_minus_t : (fun _ => π (κ i)) ∈ (c.z'.step (((i : ℕ) : ℝ) - c.R)).1 := by
      rw [← neg_sub, ← hc]
      exact (Submodule.mem_inf.1 (hπ.mem (κ i))).2
    exact (le_iSup (fun j : Fin (2 * c.R + 1) => 𝔟.div_nat_map g c.z c.R j ⊓ c.z'.step (j - c.R))
      ⟨i, by omega⟩) (Submodule.mem_inf.2 ⟨hcell, h_le_two_s_minus_t⟩)
  · have hm := hπ.mem (κ i)
    rw [sub_is_bot_below_neg_R c (m := c.R - i) (by omega)] at hm
    rw [(Submodule.mem_bot K).1 hm]; exact Submodule.zero_mem _

theorem double_sum_weighted (f : ℕ → ℝ) (N : ℕ) :
    ∑ d ∈ Finset.range N, ∑ i ∈ Finset.range (d + 1), f i = ∑ i ∈ Finset.range N, (N - i : ℝ) * f i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [Finset.sum_range_succ, Nat.cast_succ, add_sub_right_comm _ (1 : ℝ), add_mul, one_mul,
      Finset.sum_add_distrib]
    ring

private theorem arithmetic_series_sum (k : ℕ) : ∑ i ∈ Finset.range k, ((k : ℝ) - i) = k * (k + 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Finset.sum_range_succ, Nat.cast_succ, add_sub_right_comm _ (1 : ℝ), Finset.sum_add_distrib, ih,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    ring

variable {x : M.F} {R : ℕ}

private theorem step_is_top_below_bound (hx : is_step_function_matrix_step_filtration_foundations x R) {a : ℝ} (ha : a ≤ -R) : x.step a = ⊤ :=
  top_unique (hx.2.1 ▸ x.anti ha)

private theorem weighted_step_rank_sum_formula (hx : is_step_function_matrix_step_filtration_foundations x R) {N : ℕ} (hN : 2 * R ≤ N) :
    ∑ i ∈ Finset.range N, (N - i : ℝ) * theta_log_map (x.step (R - i)) =
      (p_adic_norm_formula x ^ 2 + (2 * (N - R) + 1) * x.step_mean + (N - R) * (N - R + 1) * M.lift_sum_formula) / 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  have htop : ∀ i : ℕ, theta_log_map (x.step (R - (2 * R + i : ℕ))) = M.lift_sum_formula := fun i => by
    rw [step_is_top_below_bound hx (by push_cast; linarith), rank_top_formula]; simp
  have h_sieve_weight_2 := hx.eq_integral_step
  have h_red := hx.norm_sq_of_G_eq_j_times_v
  set A := ∑ i ∈ Finset.range (2 * R), theta_log_map (x.step (R - i))
  set B := ∑ i ∈ Finset.range (2 * R), (i : ℝ) * theta_log_map (x.step (R - i))
  have h1 : ∑ i ∈ Finset.range (2 * R), (((2 * R + k : ℕ) : ℝ) - i) * theta_log_map (x.step (R - i)) =
      (2 * R + k) * A - B := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  have h2 : ∑ i ∈ Finset.range (2 * R), (2 * ((R : ℝ) - i) - 1) * theta_log_map (x.step (R - i)) =
      (2 * R - 1) * A - 2 * B := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h3 : ∑ i ∈ Finset.range k, (((2 * R + k : ℕ) : ℝ) - ((2 * R + i : ℕ) : ℝ)) *
      theta_log_map (x.step (R - (2 * R + i : ℕ))) = k * (k + 1) / 2 * M.lift_sum_formula := by
    simp only [htop]
    rw [← Finset.sum_mul, ← arithmetic_series_sum k]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  rw [Finset.sum_range_add, h1, h3]
  push_cast
  linear_combination (-(2 * R + 2 * k + 1 : ℝ) / 2) * h_sieve_weight_2 + (-1 / 2 : ℝ) * (h_red + h2)

theorem step_rank_sum_pair_formula (hx : is_step_function_matrix_step_filtration_foundations x R) {N : ℕ} (hN : 2 * R ≤ N) :
    ∑ i ∈ Finset.range N, theta_log_map (x.step (R - i)) = x.step_mean + (N - R) * M.lift_sum_formula ∧
    ∑ i ∈ Finset.range N, (N - i : ℝ) * theta_log_map (x.step (R - i)) =
      (p_adic_norm_formula x ^ 2 + (2 * (N - R) + 1) * x.step_mean + (N - R) * (N - R + 1) * M.lift_sum_formula) / 2 := by
  refine ⟨?_, weighted_step_rank_sum_formula hx hN⟩
  have h1 := weighted_step_rank_sum_formula hx (N := N + 1) (by omega)
  have h0 := weighted_step_rank_sum_formula hx hN
  have hN' : theta_log_map (x.step (R - N)) = M.lift_sum_formula := by
    have : (2 * R : ℝ) ≤ N := by exact_mod_cast hN
    rw [step_is_top_below_bound hx (by linarith), rank_top_formula]; simp
  have hs := double_sum_weighted (fun i => theta_log_map (x.step (R - i))) (N + 1)
  rw [Finset.sum_range_succ (fun d => ∑ i ∈ Finset.range (d + 1), theta_log_map (x.step (R - i))) N, double_sum_weighted,
    Finset.sum_range_succ (fun i => theta_log_map (x.step (R - i))) N, hN'] at hs
  push_cast at h1 hs
  linarith

theorem double_sum_step_rank_upper_bound (hx : is_step_function_matrix_step_filtration_foundations x R) {a : ℝ} {s : ℕ} (ha : a + s = R) {n : ℕ} (hn : 2 * R ≤ n) :
    ∑ d ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (d + 1), theta_log_map (x.step (a - i)) ≤
      ((n + 2).choose 2 : ℕ) * M.lift_sum_formula - (n + 1) * probabilistic_independence_bounds.linear_function_of_x x a + probabilistic_independence_bounds.product_sum_exchange x a := by
  obtain rfl : a = R - s := by linarith
  rw [double_sum_weighted (fun i => theta_log_map (x.step (R - s - i))) (n + 1)]
  have hb := weighted_step_rank_sum_formula hx (N := s + (n + 1)) (by omega)
  rw [Finset.sum_range_add] at hb
  have ht : ∀ i ∈ Finset.range (n + 1),
      (((s + (n + 1) : ℕ) : ℝ) - ((s + i : ℕ) : ℝ)) * theta_log_map (x.step (R - ((s + i : ℕ) : ℝ))) =
        (((n + 1 : ℕ) : ℝ) - i) * theta_log_map (x.step (R - s - i)) := fun i _ => by
    push_cast; ring_nf
  rw [Finset.sum_congr rfl ht] at hb
  have hnn : 0 ≤ ∑ i ∈ Finset.range s, (((s + (n + 1) : ℕ) : ℝ) - i) * theta_log_map (x.step (R - i)) := by
    refine Finset.sum_nonneg fun i hi => mul_nonneg ?_ ENNReal.toReal_nonneg
    have : (i : ℝ) < s := by exact_mod_cast Finset.mem_range.1 hi
    push_cast; linarith
  rw [Nat.cast_choose_two, probabilistic_independence_bounds.linear_function_of_x, probabilistic_independence_bounds.product_sum_exchange]
  push_cast at hb hnn ⊢
  linear_combination hb + hnn

end step_filtration_projection
end entropy_decomposition_determinant.matrix_step_filtration_foundations
