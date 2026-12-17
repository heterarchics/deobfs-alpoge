module
public import Proofs.height_bound_algebraic_independence

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_algebraic_independence
open NumberField Height Module diophantine_approximation_height_bounds

section Height
variable {F : Type} [Field F] [NumberField F]

private lemma finrank_positive_height_bound_algebraic_independence : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos

private lemma total_weight_equals_finrank : ((totalWeight F : ℕ) : ℝ) = finrank ℚ F := by
  exact_mod_cast totalWeight_eq_finrank F

private lemma ht_nonneg_height_degree_bounds_3 (x : F) : 0 ≤ ht x := div_nonneg (zero_le_logHeight₁ x) finrank_positive_height_bound_algebraic_independence.le

private lemma height_zero_height_bound_algebraic_independence : ht (0 : F) = 0 := by unfold ht; rw [logHeight₁_zero, zero_div]

private lemma height_one_height_bound_algebraic_independence : ht (1 : F) = 0 := by unfold ht; rw [logHeight₁_one, zero_div]

private lemma height_add_le_log2_add_height_bound_algebraic_independence (x y : F) : ht (x + y) ≤ Real.log 2 + ht x + ht y := by
  have hd := finrank_positive_height_bound_algebraic_independence (F := F)
  have h := logHeight₁_add_le x y
  rw [total_weight_equals_finrank] at h
  unfold ht
  rw [show Real.log 2 = finrank ℚ F * Real.log 2 / finrank ℚ F from
    (mul_div_cancel_left₀ (Real.log 2) hd.ne').symm, ← add_div, ← add_div]
  gcongr

private lemma height_mul_le_add_height_bound_algebraic_independence (x y : F) : ht (x * y) ≤ ht x + ht y := by
  unfold ht
  rw [← add_div]
  gcongr
  exact logHeight₁_mul_le x y

private lemma height_inv_eq_height_bound_algebraic_independence (x : F) : ht x⁻¹ = ht x := by unfold ht; rw [logHeight₁_inv]

private lemma height_neg_eq_height_bound_algebraic_independence (x : F) : ht (-x) = ht x := by unfold ht; rw [logHeight₁_neg]

private lemma height_nat_le_mul_log2 (n : ℕ) : ht (n : F) ≤ n * Real.log 2 := by
  induction n with
  | zero => simp only [Nat.cast_zero, zero_mul, height_zero_height_bound_algebraic_independence, le_refl]
  | succ n ih =>
    push_cast
    have h := height_add_le_log2_add_height_bound_algebraic_independence (n : F) 1
    rw [height_one_height_bound_algebraic_independence] at h
    linarith

private lemma height_int_le_natAbs_mul_log2 (a : ℤ) : ht (a : F) ≤ a.natAbs * Real.log 2 := by
  rcases Int.natAbs_eq a with h | h
  · have e : (a : F) = (a.natAbs : F) := by
      conv_lhs => rw [h]
      exact Int.cast_natCast _
    rw [e]
    exact height_nat_le_mul_log2 _
  · have e : (a : F) = -(a.natAbs : F) := by
      conv_lhs => rw [h]
      rw [Int.cast_neg, Int.cast_natCast]
    rw [e, height_neg_eq_height_bound_algebraic_independence]
    exact height_nat_le_mul_log2 _

private lemma height_rat_le_bound (r : ℚ) : ht (r : F) ≤ (r.num.natAbs + r.den) * Real.log 2 := by
  rw [Rat.cast_def, div_eq_mul_inv]
  have h1 := height_mul_le_add_height_bound_algebraic_independence (r.num : F) (r.den : F)⁻¹
  rw [height_inv_eq_height_bound_algebraic_independence] at h1
  have h2 := height_int_le_natAbs_mul_log2 (F := F) r.num
  have h3 := height_nat_le_mul_log2 (F := F) r.den
  linarith

end Height

section Value
variable {K F : Type} [Field K] [Field F]

private lemma val_agrees_with_phi_height_bound_roth_theorem_2 (z : valuation_data_diophantine_approximation_framework_2 K F) {x : K} (hx : x ∈ z.A) : z.val x = z.φ ⟨x, hx⟩ := by
  simp [valuation_data_diophantine_approximation_framework_2.val, hx]

private lemma valuation_zero_height_bound_algebraic_independence (z : valuation_data_diophantine_approximation_framework_2 K F) : z.val 0 = 0 := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z (zero_mem _)]
  exact map_zero z.φ

private lemma valuation_one_height_bound_algebraic_independence (z : valuation_data_diophantine_approximation_framework_2 K F) : z.val 1 = 1 := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z (one_mem _)]
  exact map_one z.φ

private lemma valuation_additive_height_bound_algebraic_independence (z : valuation_data_diophantine_approximation_framework_2 K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x + y) = z.val x + z.val y := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z (add_mem hx hy), val_agrees_with_phi_height_bound_roth_theorem_2 z hx, val_agrees_with_phi_height_bound_roth_theorem_2 z hy, ← map_add]
  rfl

private lemma valuation_val_mul (z : valuation_data_diophantine_approximation_framework_2 K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z (mul_mem hx hy), val_agrees_with_phi_height_bound_roth_theorem_2 z hx, val_agrees_with_phi_height_bound_roth_theorem_2 z hy, ← map_mul]
  rfl

private lemma valuation_preserves_inversion (z : valuation_data_diophantine_approximation_framework_2 K F) {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) : z.val x⁻¹ = (z.val x)⁻¹ := by
  by_cases h0 : x = 0
  · rw [h0, inv_zero, valuation_zero_height_bound_algebraic_independence, inv_zero]
  · have h : z.val x * z.val x⁻¹ = 1 := by rw [← valuation_val_mul z hx hx', mul_inv_cancel₀ h0, valuation_one_height_bound_algebraic_independence]
    exact (inv_eq_of_mul_eq_one_right h).symm

private lemma val_nat (z : valuation_data_diophantine_approximation_framework_2 K F) (n : ℕ) : z.val (n : K) = n := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z (natCast_mem _ n)]
  have e : (⟨(n : K), natCast_mem _ n⟩ : z.A) = (n : z.A) := Subtype.ext (by simp)
  rw [e, map_natCast]

private lemma val_int (z : valuation_data_diophantine_approximation_framework_2 K F) (a : ℤ) : z.val (a : K) = a := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z (intCast_mem _ a)]
  have e : (⟨(a : K), intCast_mem _ a⟩ : z.A) = (a : z.A) := Subtype.ext (by simp)
  rw [e, map_intCast]

private lemma val_rat [CharZero K] [CharZero F] (z : valuation_data_diophantine_approximation_framework_2 K F) (r : ℚ) (hr : (r : K) ∈ z.A) :
    z.val (r : K) = (r : F) := by
  have e1 := valuation_val_mul z hr (natCast_mem _ r.den)
  have e2 : (r : K) * r.den = r.num := by
    rw [Rat.cast_def, div_mul_cancel₀]
    exact_mod_cast r.den_nz
  rw [e2, val_int, val_nat] at e1
  have eval_rename_sum_inr_eq_aeval_map : (r : F) = r.num / r.den := Rat.cast_def r
  rw [eval_rename_sum_inr_eq_aeval_map, eq_div_iff (by exact_mod_cast r.den_nz)]
  exact e1.symm

end Value

private theorem northcott_height_bound_height_bound_algebraic_independence {K : Type} [Field K] [CharZero K] {τ : Type} [Fintype τ] (y : τ → K) {f : K}
    (hf : f ∈ IntermediateField.adjoin ℚ (Set.range y)) :
    ∃ (G : Finset K) (C : ℝ), 0 ≤ C ∧ ∀ (F : Type) [Field F] [NumberField F] (z : valuation_data_diophantine_approximation_framework_2 K F),
      (∀ g ∈ G, g ∈ z.A) → f ∈ z.A ∧ ht (z.val f) ≤ C * (1 + ∑ i, ht (z.val (y i))) := by
  classical
  have hS : ∀ (F : Type) [Field F] [NumberField F] (z : valuation_data_diophantine_approximation_framework_2 K F), 0 ≤ ∑ i, ht (z.val (y i)) :=
    fun F _ _ z => Finset.sum_nonneg fun i _ => ht_nonneg_height_degree_bounds_3 _
  have nonvanishing_log_representation : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  induction hf using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    refine ⟨{y i}, 1, zero_le_one, fun F _ _ z hz => ⟨hz _ (Finset.mem_singleton_self _), ?_⟩⟩
    have h : ht (z.val (y i)) ≤ ∑ j, ht (z.val (y j)) :=
      Finset.single_le_sum (f := fun j => ht (z.val (y j))) (fun j _ => ht_nonneg_height_degree_bounds_3 _) (Finset.mem_univ i)
    linarith
  | algebraMap r =>
    rw [eq_ratCast (algebraMap ℚ K) r]
    refine ⟨{(r : K)}, (r.num.natAbs + r.den) * Real.log 2, mul_nonneg (by positivity) nonvanishing_log_representation,
      fun F _ _ z hz => ⟨hz _ (Finset.mem_singleton_self _), ?_⟩⟩
    rw [val_rat z r (hz _ (Finset.mem_singleton_self _))]
    have h := height_rat_le_bound (F := F) r
    have h' := hS F z
    have hc : 0 ≤ ((r.num.natAbs : ℝ) + r.den) * Real.log 2 := mul_nonneg (by positivity) nonvanishing_log_representation
    nlinarith [mul_nonneg hc h']
  | add x x' _ _ ih ih' =>
    obtain ⟨G, C, hC, h⟩ := ih
    obtain ⟨G', C', hC', h'⟩ := ih'
    refine ⟨G ∪ G', Real.log 2 + C + C', by linarith, fun F _ _ z hz => ?_⟩
    obtain ⟨hx, b⟩ := h F z fun g hg => hz g (Finset.mem_union_left _ hg)
    obtain ⟨hx', b'⟩ := h' F z fun g hg => hz g (Finset.mem_union_right _ hg)
    refine ⟨add_mem hx hx', ?_⟩
    rw [valuation_additive_height_bound_algebraic_independence z hx hx']
    have s := height_add_le_log2_add_height_bound_algebraic_independence (z.val x) (z.val x')
    have h0 := hS F z
    nlinarith [mul_nonneg nonvanishing_log_representation h0]
  | mul x x' _ _ ih ih' =>
    obtain ⟨G, C, hC, h⟩ := ih
    obtain ⟨G', C', hC', h'⟩ := ih'
    refine ⟨G ∪ G', C + C', by linarith, fun F _ _ z hz => ?_⟩
    obtain ⟨hx, b⟩ := h F z fun g hg => hz g (Finset.mem_union_left _ hg)
    obtain ⟨hx', b'⟩ := h' F z fun g hg => hz g (Finset.mem_union_right _ hg)
    refine ⟨mul_mem hx hx', ?_⟩
    rw [valuation_val_mul z hx hx']
    have s := height_mul_le_add_height_bound_algebraic_independence (z.val x) (z.val x')
    nlinarith
  | inv x _ ih =>
    obtain ⟨G, C, hC, h⟩ := ih
    refine ⟨insert x⁻¹ G, C, hC, fun F _ _ z hz => ?_⟩
    obtain ⟨hx, b⟩ := h F z fun g hg => hz g (Finset.mem_insert_of_mem hg)
    have hx' := hz _ (Finset.mem_insert_self _ _)
    refine ⟨hx', ?_⟩
    rw [valuation_preserves_inversion z hx hx', height_inv_eq_height_bound_algebraic_independence]
    exact b

theorem adjoin_height_bound_main : adjoin_height_bound := by
  intro K _ _ τ _ y E hE
  classical
  choose G C hC h using fun f : E => northcott_height_bound_height_bound_algebraic_independence y (hE f f.2)
  refine ⟨Finset.univ.biUnion G, ∑ f, C f, Finset.sum_nonneg fun f _ => hC f, ?_⟩
  intro F _ _ z hz f hf
  have hS : 0 ≤ 1 + ∑ i, ht (z.val (y i)) := by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => ht_nonneg_height_degree_bounds_3 (z.val (y i))
    linarith
  obtain ⟨-, b⟩ := h ⟨f, hf⟩ F z fun g hg => hz g (Finset.mem_biUnion.mpr ⟨⟨f, hf⟩, Finset.mem_univ _, hg⟩)
  calc ht (z.val f) ≤ C ⟨f, hf⟩ * (1 + ∑ i, ht (z.val (y i))) := b
    _ ≤ (∑ f, C f) * (1 + ∑ i, ht (z.val (y i))) :=
      mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun f _ => hC f) (Finset.mem_univ _)) hS

end bounded_height_framework.V.height_bound_algebraic_independence
