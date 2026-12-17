module

public import Proofs.matrix_rank_bounds
public import Proofs.submodule_invariance

@[expose] public section

open scoped BigOperators NNReal
noncomputable section
namespace entropy_decomposition_determinant.matrix_step_filtration_foundations
namespace step_filtration_projection
open matroid_structure_entropy_decomposition_determinant_2.Sub finite_strict_complete_distance normed_smul_metric_space
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (c : pair_with_step_bound M)

def step_intersection (m : ℤ) : M.Sub Unit := c.z.step m ⊓ c.z'.step (-m)

structure projection_structure_step_filtration_projection (m : ℤ) (π : Module.End K M.W) : Prop where
  mem : ∀ w, (fun _ => π w) ∈ (step_intersection c m).1
  fix : ∀ w, (fun _ => w) ∈ (step_intersection c m).1 → π w = w
  sub : ∀ w, (fun _ => w) ∈ (c.z.step m).1 → (fun _ => w - π w) ∈ (c.z.step (m + 1)).1
  zero : ∀ w, (fun _ => w) ∈ (c.z.step (m + 1)).1 → π w = 0
  keep : ∀ S : M.Sub Unit, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level c.z c.z' S → ∀ w, (fun _ => w) ∈ S.1 → (fun _ => π w) ∈ S.1

theorem projection_exists (m : ℤ) : ∃ π, projection_structure_step_filtration_projection c m π := by
  obtain ⟨π, idem, greedy_orthogonal_outside, sum, mapped_sub, up, -, keep⟩ := c.idempotent_decomposition_from_equivalence
  have one_minus_em_idempotent : ∀ i w, (π i).1 ((π i).1 w) = (π i).1 w := fun i w =>
    LinearMap.congr_fun (congrArg Subtype.val (idem i)) w
  have h_proj_orthogonal : ∀ i i', i ≠ i' → ∀ w, (π i).1 ((π i').1 w) = 0 := fun i i' h w =>
    LinearMap.congr_fun (congrArg Subtype.val (greedy_orthogonal_outside i i' h)) w
  have mem : ∀ i w, (fun _ => (π i).1 w) ∈ (step_intersection c i).1 := fun i w => (mapped_sub i).le ⟨fun _ => w, trivial, rfl⟩
  have kill : ∀ i n : ℤ, i < n → ∀ w, (fun _ => w) ∈ (c.z.step n).1 → (π i).1 w = 0 := fun i n h w hw => by
    have : c.z.step n ≤ map_algEndo (1 - π i) ⊤ := (up n).trans_le <| iSup₂_le fun i' hi' => by
      rintro _ ⟨x, -, rfl⟩
      exact ⟨fun u => (π i').1 (x u), trivial, funext fun u => by simp [h_proj_orthogonal i i' (by omega)]⟩
    obtain ⟨x, -, e⟩ := this hw
    rw [← congrFun e ()]
    simp [one_minus_em_idempotent]
  refine ⟨(π m).1, mem m, fun w hw => ?_, fun w hw => ?_, fun w hw => kill m (m + 1) (by omega) w ?_,
    fun S hS w hw => (keep S).1 hS m ⟨_, hw, rfl⟩⟩
  · obtain ⟨x, -, e⟩ := (mapped_sub m).ge hw
    rw [← congrFun e ()]
    exact one_minus_em_idempotent m _
  · have e : (fun _ : Unit => w - (π m).1 w) =
        ∑ i ∈ Finset.Icc (-(c.R : ℤ)) c.R, fun _ : Unit => (π i).1 (w - (π m).1 w) := by
      funext u
      simpa using (LinearMap.congr_fun (congrArg Subtype.val sum) (w - (π m).1 w)).symm
    rw [e]
    refine Submodule.sum_mem _ fun i _ => ?_
    rcases lt_trichotomy i m with h | rfl | h
    · rw [map_sub, kill i m h w hw, h_proj_orthogonal i m h.ne, sub_zero]
      exact Submodule.zero_mem _
    · rw [map_sub, one_minus_em_idempotent, sub_self]
      exact Submodule.zero_mem _
    · exact c.z.anti (by exact_mod_cast h) (mem i _).1
  · exact_mod_cast hw

theorem step_next_disjoint_from_intersection (m : ℤ) : c.z.step (m + 1) ⊓ step_intersection c m = ⊥ := by
  obtain ⟨π, hπ⟩ := projection_exists c m
  exact le_bot_iff.1 fun x hx => mem_submodule_bot_iff.2 (funext fun _ => (hπ.fix _ hx.2).symm.trans (hπ.zero _ hx.1))

theorem intersection_trivial_below_bound {m : ℤ} (h : m < -c.R) : step_intersection c m = ⊥ :=
  le_bot_iff.1 (inf_le_right.trans ((c.z'.anti (by exact_mod_cast (by omega : (c.R : ℤ) + 1 ≤ -m))).trans
    c.pair_snd_has_int_bound.2.2.le))

theorem sum_of_submodule_dims_bound {T : M.Sub Unit} {Y : ℕ → M.Sub Unit} (N : ℕ) (hT : ∀ i < N, Y i ≤ T)
    (hY : ∀ i, Y i ≤ step_intersection c (c.R - i)) : ∑ i ∈ Finset.range N, log_cubed_bound (Y i) ≤ log_cubed_bound T := by
  have h : ∀ n ≤ N, ∑ i ∈ Finset.range n, log_cubed_bound (Y i) ≤ log_cubed_bound (M := M) (T ⊓ c.z.step ((c.R - n : ℤ) + 1)) := by
    intro n hn
    induction n with
    | zero => simpa using rank_nonneg_matrix_rank_submodule _
    | succ n ih =>
      have h₁ := modular_law (M := M) (T ⊓ c.z.step ((c.R - n : ℤ) + 1)) (Y n)
      have h₂ : T ⊓ c.z.step ((c.R - n : ℤ) + 1) ⊓ Y n = ⊥ :=
        le_bot_iff.1 ((inf_le_inf inf_le_right (hY n)).trans (step_next_disjoint_from_intersection c _).le)
      have h₃ : T ⊓ c.z.step ((c.R - n : ℤ) + 1) ⊔ Y n ≤ T ⊓ c.z.step ((c.R - (n + 1 : ℕ) : ℤ) + 1) :=
        sup_le (inf_le_inf_left _ (c.z.anti (by push_cast; linarith)))
          (le_inf (hT n hn) ((hY n).trans (inf_le_left.trans (c.z.anti (by push_cast; linarith)))))
      rw [h₂, val_bot_eq_zero_matroid_filtration_valuation] at h₁
      rw [Finset.sum_range_succ]
      linarith [ih (by omega), rank_mono_x h₃]
  exact (h N le_rfl).trans (rank_mono_x inf_le_left)

theorem step_intersection_shift_bound {x : M.F} {R q : ℕ} (hx : is_step_function_matrix_step_filtration_foundations x R) (hq : q ≠ 0) (m a : ℤ) :
    step_intersection c m ⊓ x.step a ≤ (x ⊞₂ (q : ℝ≥0) • c.z').step (a - q * m : ℤ) := by
  rw [hx.add_step (c.pair_snd_has_int_bound.smul q)]
  refine le_iSup_of_le a (le_inf inf_le_right (inf_le_left.trans (inf_le_right.trans ?_)))
  rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div (by exact_mod_cast hq)]
  refine c.z'.anti (le_of_eq ?_)
  push_cast
  field_simp
  ring

theorem trunc_cast_le_explicit {q e : ℕ} (x : Fin e → M.W) (i : Fin q) :
    base_tag_true M.W (trunc K q e) x i = if h : (i : ℕ) < e then x ⟨i, h⟩ else 0 := by
  rw [mulVec_apply_x]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i, h⟩ (fun j _ hj => by simp [trunc, Fin.ext_iff.not.1 hj.symm]) (by simp)]
    simp [trunc]
  · exact Finset.sum_eq_zero fun j _ => by rw [trunc, ite_eq_right (by omega), zero_smul]

theorem projection_structure_step_filtration_projection.projection_preserves_basis_element {𝔟 : integral_element_structure M} {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {e : ℕ} {κ : Fin e → M.W}
    (hκ : base_tag_true M.W (matrix_to_companion_matrix g e) κ ∈ (𝔟.b e).1) {i : Fin e}
    (h : ∀ i' : Fin e, (fun _ => κ i') ∈ (c.z.step (c.R - i' + if (i' : ℕ) < i then 1 else 0)).1)
    {π} (hπ : projection_structure_step_filtration_projection c (c.R - i) π) : (fun _ => π (κ i)) ∈ (𝔟.proj_map_2 g c).1 := by
  rcases lt_or_ge (2 * c.R) i with hi | hi
  · exact bot_le (a := 𝔟.proj_map_2 g c) ((intersection_trivial_below_bound c (by omega)).le (hπ.mem _))
  have hcell : (fun _ => κ i) ∈ (𝔟.stab_sup_pi g c.z c.R i).1 := by
    refine le_sup_left (b := c.z.step (c.R - i + 1)) (a := matroid_structure_entropy_decomposition_determinant_2.Sub.map _ _) ⟨base_tag_true M.W (trunc K _ e) κ, ⟨?_, ?_⟩, ?_⟩
    · exact le_iSup (fun e => (((𝔟.b e).reindex_T (matrix_to_companion_matrix g e)).map (trunc K (2 * c.R + 1) e) : M.Sub _)) e ⟨κ, hκ, rfl⟩
    · refine (pi_sub_mem_iff _ _).2 fun i' => ?_
      rw [trunc_cast_le_explicit]
      by_cases h₁ : (i' : ℕ) < e
      · rw [dite_eq_left h₁]
        exact h ⟨i', h₁⟩
      · rw [dite_eq_right h₁]
        exact Submodule.zero_mem _
    · funext _
      rw [mulVec_apply_x, Finset.sum_eq_single ⟨i, by omega⟩
        (fun j _ hj => by rw [mv_polynomial_var_image, ite_eq_right fun h => hj (Fin.ext h), zero_smul]) (by simp)]
      simp [mv_polynomial_var_image, trunc_cast_le_explicit]
  rw [← integral_element_structure.basis_transform_step_decomposition_identity hg 𝔟 c i hi] at hcell
  obtain ⟨y, hy, y', hy', e⟩ := submodule_sup_mem_iff.1 hcell
  rw [← congrFun e (), Pi.add_apply, map_add, hπ.zero (y' ()) (by simpa using hy'), add_zero]
  exact hπ.keep _ (integral_element_structure.proj_map_integrality hg 𝔟 c) _ hy.1

theorem double_sum_range_reindex (f : ℕ → ℝ) (N : ℕ) :
    ∑ d ∈ Finset.range N, ∑ i ∈ Finset.range (d + 1), f i = ∑ i ∈ Finset.range N, (N - i : ℝ) * f i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ, ← add_assoc,
      ← Finset.sum_add_distrib]
    push_cast
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · ring

variable {x : M.F} {R : ℕ}

theorem filtration_step_sum_formulas (hx : is_step_function_matrix_step_filtration_foundations x R) {N : ℕ} (hN : 2 * R ≤ N) :
    ∑ i ∈ Finset.range N, log_cubed_bound (x.step (R - i)) = x.step_mean + (N - R) * M.top_val ∧
    ∑ i ∈ Finset.range N, (N - i : ℝ) * log_cubed_bound (x.step (R - i)) =
      (norm_from_origin x ^ 2 + (2 * (N - R) + 1) * x.step_mean + (N - R) * (N - R + 1) * M.top_val) / 2 := by
  induction N, hN using Nat.le_induction with
  | base =>
    have h₁ := hx.F_image_has_zero_mean
    have h₂ := hx.rep_norm_squared
    have e : ∑ i ∈ Finset.range (2 * R), ((2 * R : ℕ) - i : ℝ) * log_cubed_bound (x.step (R - i)) =
        (∑ i ∈ Finset.range (2 * R), (2 * (R - i : ℝ) - 1) * log_cubed_bound (x.step (R - i)) +
          (2 * R + 1) * ∑ i ∈ Finset.range (2 * R), log_cubed_bound (x.step (R - i))) / 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by push_cast; ring
    rw [e, ← h₁, h₂]
    push_cast
    constructor <;> ring
  | succ N hN ih =>
    have top : log_cubed_bound (x.step (R - N)) = M.top_val := by
      have : (2 * R : ℝ) ≤ N := by exact_mod_cast hN
      rw [top_unique (hx.2.1.ge.trans (x.anti (by linarith)))]
      rfl
    rw [← double_sum_range_reindex] at ih ⊢
    rw [Finset.sum_range_succ _ N, Finset.sum_range_succ _ N, Finset.sum_range_succ _ N, ih.1, ih.2, top]
    push_cast
    constructor <;> ring

theorem double_sum_bound_by_binomial (hx : is_step_function_matrix_step_filtration_foundations x R) {a : ℝ} {s : ℕ} (ha : a + s = R) {n : ℕ} (hn : 2 * R ≤ n) :
    ∑ d ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (d + 1), log_cubed_bound (x.step (a - i)) ≤
      ((n + 2).choose 2 : ℕ) * M.top_val - (n + 1) * probabilistic_independence_bounds.linear_function_of_x x a + probabilistic_independence_bounds.quadratic_expression_probabilistic_independence_bounds x a := by
  have h := (filtration_step_sum_formulas hx (N := s + (n + 1)) (by omega)).2
  have h₀ : 0 ≤ ∑ i ∈ Finset.range s, ((s + (n + 1) : ℕ) - i : ℝ) * log_cubed_bound (x.step (R - i)) :=
    Finset.sum_nonneg fun i hi => mul_nonneg
      (sub_nonneg.2 (by have := Finset.mem_range.1 hi; exact_mod_cast (by omega))) (rank_nonneg_matrix_rank_submodule _)
  have e : ∑ i ∈ Finset.range (n + 1), ((s + (n + 1) : ℕ) - (s + i : ℕ) : ℝ) * log_cubed_bound (x.step (R - (s + i : ℕ))) =
      ∑ i ∈ Finset.range (n + 1), ((n + 1 : ℕ) - i : ℝ) * log_cubed_bound (x.step (a - i)) :=
    Finset.sum_congr rfl fun i _ => by
      rw [show (R - (s + i : ℕ) : ℝ) = a - i by push_cast; linarith]
      push_cast
      ring
  rw [Finset.sum_range_add, e, ← ha] at h
  rw [← ha] at h₀
  rw [double_sum_range_reindex, Nat.cast_choose_two, probabilistic_independence_bounds.linear_function_of_x, probabilistic_independence_bounds.quadratic_expression_probabilistic_independence_bounds]
  push_cast at h h₀ ⊢
  linarith

end step_filtration_projection
end entropy_decomposition_determinant.matrix_step_filtration_foundations
