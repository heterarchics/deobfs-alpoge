module

public import Proofs.sieve_weighted_measure
public import Proofs.admissible_density_projection
public import Proofs.convex_finsum_properties
public import Proofs.kernel_equivariance_local
public import Proofs.entropy_dependence_restriction

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.jacobian_chart_compatibility_lifting.crt_entropy_invariance

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

def zmod_prod_equiv (N s : ℕ) [NeZero N] [NeZero s] : ZMod (N * s) ≃ ZMod s × ZMod N where
  toFun x := (((x.val / N : ℕ) : ZMod s), ((x.val % N : ℕ) : ZMod N))
  invFun p := ((N * p.1.val + p.2.val : ℕ) : ZMod (N * s))
  left_inv x := by
    have hN : 0 < N := NeZero.pos N
    have hx : x.val < N * s := ZMod.val_lt x
    show ((N * ((x.val / N : ℕ) : ZMod s).val + ((x.val % N : ℕ) : ZMod N).val : ℕ) : ZMod (N * s)) = x
    rw [ZMod.val_natCast_of_lt (Nat.div_lt_of_lt_mul hx), ZMod.val_natCast_of_lt (Nat.mod_lt _ hN),
      Nat.div_add_mod, ZMod.natCast_zmod_val]
  right_inv p := by
    have hN : 0 < N := NeZero.pos N
    have h1 : p.1.val < s := ZMod.val_lt p.1
    have h2 : p.2.val < N := ZMod.val_lt p.2
    have hlt : N * p.1.val + p.2.val < N * s :=
      calc N * p.1.val + p.2.val < N * p.1.val + N := Nat.add_lt_add_left h2 _
        _ = N * (p.1.val + 1) := by ring
        _ ≤ N * s := Nat.mul_le_mul_left _ h1
    have boolean_component_weight : ((N * p.1.val + p.2.val : ℕ) : ZMod (N * s)).val = N * p.1.val + p.2.val :=
      ZMod.val_natCast_of_lt hlt
    have hd : (N * p.1.val + p.2.val) / N = p.1.val := by
      rw [Nat.mul_add_div hN, Nat.div_eq_of_lt h2, add_zero]
    have hm : (N * p.1.val + p.2.val) % N = p.2.val := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
    show (((((N * p.1.val + p.2.val : ℕ) : ZMod (N * s)).val / N : ℕ) : ZMod s),
      ((((N * p.1.val + p.2.val : ℕ) : ZMod (N * s)).val % N : ℕ) : ZMod N)) = p
    rw [boolean_component_weight, hd, hm, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

theorem zmod_prod_equiv_fst_val (N s : ℕ) [NeZero N] [NeZero s] (x : ZMod (N * s)) :
    (zmod_prod_equiv N s x).1.val = x.val / N :=
  ZMod.val_natCast_of_lt (Nat.div_lt_of_lt_mul (ZMod.val_lt x))

theorem zmod_prod_equiv_snd_val (N s : ℕ) [NeZero N] [NeZero s] (x : ZMod (N * s)) :
    (zmod_prod_equiv N s x).2.val = x.val % N :=
  ZMod.val_natCast_of_lt (Nat.mod_lt _ (NeZero.pos N))

def block_2 (N s Q Q₂ : ℕ) [NeZero N] [NeZero s] :
    (ZMod Q × ZMod (N * s)) × ZMod Q₂ ≃ (ZMod Q × ZMod s) × (ZMod Q₂ × ZMod N) where
  toFun p := ((p.1.1, (zmod_prod_equiv N s p.1.2).1), (p.2, (zmod_prod_equiv N s p.1.2).2))
  invFun q := ((q.1.1, (zmod_prod_equiv N s).symm (q.1.2, q.2.2)), q.2.1)
  left_inv p := by simp
  right_inv q := by simp

theorem mod_arithmetic_identity {R : Type} [CommRing R] (Q b a r : ℕ) (hb : b < Q) (hx : a + r < Q) :
    ((((b + (a + r)) % Q : ℕ)) : R) - (r : R) +
        (bif decide (b + a < Q ∧ Q ≤ b + a + r) then (Q : R) else 0) =
      ((b + a : ℕ) : R) - bif decide (Q ≤ b + a) then (Q : R) else 0 := by
  by_cases h1 : Q ≤ b + a
  · have h2 : (b + (a + r)) % Q = b + (a + r) - Q := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have h3 : ¬ (b + a < Q ∧ Q ≤ b + a + r) := by omega
    rw [h2, decide_eq_false h3, decide_eq_true h1, cond_false, cond_true, Nat.cast_sub (by omega)]
    push_cast; ring
  · by_cases h3 : Q ≤ b + a + r
    · have h2 : (b + (a + r)) % Q = b + (a + r) - Q := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have h4 : b + a < Q ∧ Q ≤ b + a + r := ⟨by omega, h3⟩
      rw [h2, decide_eq_true h4, decide_eq_false h1, cond_false, cond_true, Nat.cast_sub (by omega)]
      push_cast; ring
    · have h4 : ¬ (b + a < Q ∧ Q ≤ b + a + r) := by omega
      rw [Nat.mod_eq_of_lt (by omega), decide_eq_false h4, decide_eq_false h1, cond_false]
      push_cast; ring

theorem measure_sum_vals_bound (N : ℕ) [NeZero N] {Q s : ℕ} [NeZero Q] [NeZero s] {B : product_finite_type → ZMod Q}
    {X : product_finite_type → ZMod (N * s)} (h : uniform_random_variable (shifted_pair B X)) :
    probability_x (fun ω => (B ω).val + N * ((X ω).val / N) < Q ∧ Q ≤ (B ω).val + (X ω).val) ≤ (N : ℝ) / Q := by
  classical
  refine (independent_family_measure.probability_of_preimage h (fun z : ZMod Q × ZMod (N * s) =>
    z.1.val + N * (z.2.val / N) < Q ∧ Q ≤ z.1.val + z.2.val)).trans_le ?_
  rw [gl_index_type.probability_x, Fintype.card_prod, ZMod.card, ZMod.card]
  have hN : 0 < N := NeZero.pos N
  have hcard : ∀ inst : DecidablePred (fun z : ZMod Q × ZMod (N * s) =>
      z.1.val + N * (z.2.val / N) < Q ∧ Q ≤ z.1.val + z.2.val),
      (@Finset.filter _ _ inst Finset.univ).card ≤ (N * s) * N := by
    intro inst
    calc _ ≤ ((Finset.univ : Finset (ZMod (N * s))) ×ˢ Finset.range N).card := by
          refine Finset.card_le_card_of_injOn (fun z => (z.2, z.1.val + z.2.val - Q)) ?_ ?_
          · intro z hz
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hz
            have hd := Nat.div_add_mod z.2.val N
            have hr := Nat.mod_lt z.2.val hN
            simp only [Finset.coe_product, Finset.coe_univ, Finset.coe_range, Set.mem_prod, Set.mem_univ,
              Set.mem_Iio, true_and]
            omega
          · intro z hz z' hz' z_decomposition
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hz hz'
            simp only [Prod.mk.injEq] at z_decomposition
            obtain ⟨h2, h1⟩ := z_decomposition
            rw [h2] at h1 hz
            have : z.1.val = z'.1.val := by omega
            exact Prod.ext (ZMod.val_injective _ this) h2
      _ = (N * s) * N := by simp [Finset.card_product]
  have hQ : (0 : ℝ) < Q := by exact_mod_cast NeZero.pos Q
  have hpos : (0 : ℝ) < ((Q * (N * s) : ℕ) : ℝ) := by
    have : 0 < Q * (N * s) := Nat.pos_of_ne_zero (NeZero.ne _)
    exact_mod_cast this
  rw [div_le_div_iff₀ hpos hQ]
  calc _ ≤ ((N * s * N : ℕ) : ℝ) * Q := by gcongr; exact hcard _
    _ = _ := by push_cast; ring

theorem entropy_equals_bin_entropy {e : product_finite_type → Bool} (he : Loc e) : H e = Real.binEntropy (probability_x fun ω => e ω = true) := by
  have hs := independent_family_measure.prob_sums_to_one he (s := Finset.univ) (fun _ => Finset.mem_univ _)
  rw [Fintype.sum_bool] at hs
  rw [H, finsum_eq_sum_of_fintype, Fintype.sum_bool, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    ← hs, add_sub_cancel_left]

theorem invariance_under_group_shift {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) {Γ Δ : Type} [AddGroup Δ] (P : product_finite_type → Γ)
    (B₂ : product_finite_type → Δ) (g : Γ → Δ) : kernel_quotient_path_construction W (shifted_pair P B₂) = kernel_quotient_path_construction W (shifted_pair P fun o => B₂ o + g (P o)) := by
  refine W_eq_of_mutual_equiv (fun ω ω' h => ?_) (fun ω ω' h => ?_)
  · have h1 : P ω = P ω' := congrArg Prod.fst h
    have h2 : B₂ ω + g (P ω) = B₂ ω' + g (P ω') := congrArg Prod.snd h
    rw [h1] at h2
    exact Prod.ext h1 (add_right_cancel h2)
  · have h1 : P ω = P ω' := congrArg Prod.fst h
    have h2 : B₂ ω = B₂ ω' := congrArg Prod.snd h
    exact Prod.ext h1 (show B₂ ω + g (P ω) = B₂ ω' + g (P ω') by rw [h1, h2])

theorem dist_bound_by_entropy_crt_entropy_invariance {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) {Γ Δ Θ : Type} [AddGroup Δ]
    {P : product_finite_type → Γ} {M M' : product_finite_type → Δ} {e : product_finite_type → Θ} (hP : Loc P) (hM : Loc M) (he : Loc e) (c : Θ → Δ)
    (h : ∀ o, M' o = M o + c (e o)) :
    dist (kernel_quotient_path_construction W (shifted_pair P M')) (kernel_quotient_path_construction W (shifted_pair P M)) ≤ 2 * √(H e) := by
  have hM' : Loc M' := (hM.shifted_pair he).pair_relation_base fun ω ω' h' => by
    have h1 : M ω = M ω' := congrArg Prod.fst h'
    have h2 : e ω = e ω' := congrArg Prod.snd h'
    rw [h ω, h ω', h1, h2]
  have hA : Loc (shifted_pair P M') := hP.shifted_pair hM'
  have hA' : Loc (shifted_pair P M) := hP.shifted_pair hM
  have f1 : measurable_wrt (shifted_pair (shifted_pair P M') (shifted_pair P M)) (shifted_pair (shifted_pair P M) e) := fun ω ω' h' => by
    have h1 : P ω = P ω' := congrArg (fun z => z.1.1) h'
    have h2 : M ω = M ω' := congrArg (fun z => z.1.2) h'
    have h3 : e ω = e ω' := congrArg Prod.snd h'
    show ((P ω, M' ω), (P ω, M ω)) = ((P ω', M' ω'), (P ω', M ω'))
    rw [h ω, h ω', h1, h2, h3]
  have f2 : measurable_wrt (shifted_pair (shifted_pair P M') (shifted_pair P M)) (shifted_pair (shifted_pair P M') e) := fun ω ω' h' => by
    have h1 : P ω = P ω' := congrArg (fun z => z.1.1) h'
    have h2 : M' ω = M' ω' := congrArg (fun z => z.1.2) h'
    have h3 : e ω = e ω' := congrArg Prod.snd h'
    have h4 : M ω = M ω' := by
      rw [eq_sub_of_add_eq (h ω).symm, eq_sub_of_add_eq (h ω').symm, h2, h3]
    show ((P ω, M' ω), (P ω, M ω)) = ((P ω', M' ω'), (P ω', M ω'))
    rw [h1, h2, h4]
  have e1 : H (shifted_pair (shifted_pair P M') (shifted_pair P M)) - H (shifted_pair P M) ≤ H e := by
    have := entropy_deterministic_map (hA'.shifted_pair he) f1
    have := entropy_pair_subadditivity hA' he
    linarith
  have e2 : H (shifted_pair (shifted_pair P M') (shifted_pair P M)) - H (shifted_pair P M') ≤ H e := by
    have := entropy_deterministic_map (hA.shifted_pair he) f2
    have := entropy_pair_subadditivity hA he
    linarith
  calc dist (kernel_quotient_path_construction W (shifted_pair P M')) (kernel_quotient_path_construction W (shifted_pair P M))
      ≤ √(H (shifted_pair (shifted_pair P M') (shifted_pair P M)) - H (shifted_pair P M)) +
          √(H (shifted_pair (shifted_pair P M') (shifted_pair P M)) - H (shifted_pair P M')) := dist_W_triangle_bound hA hA'
    _ ≤ √(H e) + √(H e) := add_le_add (Real.sqrt_le_sqrt e1) (Real.sqrt_le_sqrt e2)
    _ = 2 * √(H e) := by ring

theorem main_approximation_bound_crt_entropy_invariance (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) {q₀ m s Q Q₂ : ℕ} [NeZero q₀] [NeZero s] [NeZero Q] [NeZero Q₂]
    (h_mem_3 : q₀ ^ m * s ≤ Q) (h2 : 2 * q₀ ^ m ≤ Q)
    {B : product_finite_type → ZMod Q} {X : product_finite_type → ZMod (q₀ ^ m * s)} {B₂ : product_finite_type → ZMod Q₂}
    (hu : uniform_random_variable (shifted_pair (shifted_pair B X) B₂)) (U : product_finite_type → ZMod s) (hU : ∀ o, (U o).val = (X o).val / q₀ ^ m)
    (X₀ : product_finite_type → ZMod (q₀ ^ m)) (h_x_nonneg : ∀ o, (X₀ o).val = (X o).val % q₀ ^ m) :
    ∃ M : product_finite_type → ZMod Q₂, uniform_random_variable (shifted_pair M X₀) ∧
      (∀ o, B₂ o + ((shift_label B (lift_vec_to_O X) o).val : ZMod Q₂) = M o + ((X₀ o).val : ZMod Q₂)) ∧
      ∀ y : w.A.M.F, stabilizer_of_coloring (fun o => B₂ o + ((shift_label B (lift_vec_to_O X) o).val : ZMod Q₂)) y →
        inner_product_form y (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair (shifted_pair B U) B₂)) ≤
          inner_product_form y (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant M) + 2 * norm_from_origin y * Real.sqrt (Real.binEntropy ((q₀ ^ m : ℕ) / (Q : ℝ))) := by
  classical
  obtain ⟨hBX, hB₂, hi⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp hu
  set L : product_finite_type → ZMod Q₂ := fun o => B₂ o + ((shift_label B (lift_vec_to_O X) o).val : ZMod Q₂) with hessian_def
  have hL : uniform_random_variable L ∧ Indep L (shifted_pair B X) :=
    Indep.rel_update hB₂ hi.symm fun z : ZMod Q × ZMod (q₀ ^ m * s) =>
      Equiv.addRight (((z.1 + (((z.2.val : ℤ)) : ZMod Q)).val : ZMod Q₂))
  have hUX : ∀ o, zmod_prod_equiv (q₀ ^ m) s (X o) = (U o, X₀ o) := fun o =>
    Prod.ext (ZMod.val_injective _ ((zmod_prod_equiv_fst_val _ _ _).trans (hU o).symm))
      (ZMod.val_injective _ ((zmod_prod_equiv_snd_val _ _ _).trans (h_x_nonneg o).symm))
  have hsplit : uniform_random_variable (shifted_pair (shifted_pair B U) (shifted_pair L X₀)) := by
    have h := independent_family_measure.indep_equiv_map (indep_pair_iff_probabilistic_independence_bounds_3.mpr ⟨hBX, hL.1, hL.2.symm⟩)
      (block_2 (q₀ ^ m) s Q Q₂)
    have he : (fun ω => block_2 (q₀ ^ m) s Q Q₂ (shifted_pair (shifted_pair B X) L ω)) = shifted_pair (shifted_pair B U) (shifted_pair L X₀) := by
      funext o
      show ((B o, (zmod_prod_equiv (q₀ ^ m) s (X o)).1), (L o, (zmod_prod_equiv (q₀ ^ m) s (X o)).2)) = _
      rw [hUX o]
    rw [he] at h
    exact h
  obtain ⟨support_subset_x, log_l_bound, hind⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp hsplit
  obtain ⟨h_lo, probabilistic_indep_2, h_11⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp log_l_bound
  set M : product_finite_type → ZMod Q₂ := fun o => L o - ((X₀ o).val : ZMod Q₂) with matrix_def_proof
  have proper_action_indep : uniform_random_variable M ∧ Indep M X₀ :=
    Indep.rel_update h_lo h_11 fun r : ZMod (q₀ ^ m) => Equiv.subRight ((r.val : ℕ) : ZMod Q₂)
  have h_meas_shifted_pair : measurable_wrt M (shifted_pair L X₀) :=
    independent_family_measure.loc_composed_measurable (shifted_pair L X₀) fun z => z.1 - ((z.2.val : ℕ) : ZMod Q₂)
  refine ⟨M, indep_pair_iff_probabilistic_independence_bounds_3.mpr ⟨proper_action_indep.1, probabilistic_indep_2, proper_action_indep.2⟩, fun o => (sub_add_cancel (L o) _).symm, ?_⟩
  intro y hy
  set g : ZMod Q × ZMod s → ZMod Q₂ := fun p =>
    ((p.1.val + q₀ ^ m * p.2.val : ℕ) : ZMod Q₂) -
      bif decide (Q ≤ p.1.val + q₀ ^ m * p.2.val) then (Q : ZMod Q₂) else 0 with g_def
  set c : Bool → ZMod Q₂ := fun b => bif b then (Q : ZMod Q₂) else 0 with h_c_def_4
  set e : product_finite_type → Bool := fun o => decide ((B o).val + q₀ ^ m * (U o).val < Q ∧
    Q ≤ (B o).val + q₀ ^ m * (U o).val + (X₀ o).val) with euler_eval_def
  have hx : ∀ o, q₀ ^ m * (U o).val + (X₀ o).val = (X o).val := fun o => by
    rw [hU o, h_x_nonneg o]; exact Nat.div_add_mod _ _
  have m_le_m_sq : ∀ o, (fun o => B₂ o + g (shifted_pair B U o)) o = M o + c (e o) := by
    intro o
    have h_lt_one_2 : (X o).val < Q := lt_of_lt_of_le (ZMod.val_lt _) h_mem_3
    have hs : (shift_label B (lift_vec_to_O X) o).val = ((B o).val + (q₀ ^ m * (U o).val + (X₀ o).val)) % Q := by
      rw [hx o]
      show (B o + (((X o).val : ℤ) : ZMod Q)).val = _
      rw [Int.cast_natCast, ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt h_lt_one_2]
    have key := mod_arithmetic_identity (R := ZMod Q₂) Q (B o).val (q₀ ^ m * (U o).val) (X₀ o).val (ZMod.val_lt _)
      (by rw [hx o]; exact h_lt_one_2)
    show B₂ o + ((((B o).val + q₀ ^ m * (U o).val : ℕ) : ZMod Q₂) -
        bif decide (Q ≤ (B o).val + q₀ ^ m * (U o).val) then (Q : ZMod Q₂) else 0) =
      B₂ o + (((shift_label B (lift_vec_to_O X) o).val : ℕ) : ZMod Q₂) - ((X₀ o).val : ZMod Q₂) +
        bif decide ((B o).val + q₀ ^ m * (U o).val < Q ∧
          Q ≤ (B o).val + q₀ ^ m * (U o).val + (X₀ o).val) then (Q : ZMod Q₂) else 0
    rw [hs]
    linear_combination (-1 : ZMod Q₂) * key
  have h_loc_e : Loc e := (support_subset_x.1.shifted_pair probabilistic_indep_2.1).pair_relation_base (independent_family_measure.loc_composed_measurable (shifted_pair (shifted_pair B U) X₀)
    fun z => decide (z.1.1.val + q₀ ^ m * z.1.2.val < Q ∧ Q ≤ z.1.1.val + q₀ ^ m * z.1.2.val + z.2.val))
  have hdist := dist_bound_by_entropy_crt_entropy_invariance w.A.toadmissible_structure_entropy_decomposition_determinant (M' := fun o => B₂ o + g (shifted_pair B U o)) support_subset_x.1 proper_action_indep.1.1
    h_loc_e c m_le_m_sq
  have hpr : probability_x (fun ω => e ω = true) ≤ ((q₀ ^ m : ℕ) : ℝ) / Q := by
    refine le_of_eq_of_le ?_ (measure_sum_vals_bound (q₀ ^ m) hBX)
    refine independent_family_measure.probability_congr fun ω => ?_
    simp only [euler_eval_def, decide_eq_true_eq]
    rw [← hU ω, ← hx ω]
    constructor <;> intro h <;> omega
  have h_val_integrality : ((q₀ ^ m : ℕ) : ℝ) / Q ≤ 2⁻¹ := by
    have hQ : (0 : ℝ) < Q := by exact_mod_cast NeZero.pos Q
    rw [div_le_iff₀ hQ]
    have : ((2 * q₀ ^ m : ℕ) : ℝ) ≤ Q := by exact_mod_cast h2
    push_cast at this ⊢
    linarith
  have hp0 : 0 ≤ probability_x (fun ω => e ω = true) := independent_family_measure.nonneg_modular_update_probability _
  have hH : H e ≤ Real.binEntropy (((q₀ ^ m : ℕ) : ℝ) / Q) := by
    rw [entropy_equals_bin_entropy h_loc_e]
    exact Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, hpr.trans h_val_integrality⟩ ⟨hp0.trans hpr, h_val_integrality⟩ hpr
  have aeval_injective : Indep (shifted_pair B U) M := hind.mono (independent_family_measure.indep_self _) h_meas_shifted_pair
  have height_product_bound_height_invariance_and_dependence : inner_product_form y (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair (shifted_pair B U) M)) = inner_product_form y (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant M) := by
    rw [(indep_pair_map_add_and_orthogonal (W := w.A.toadmissible_structure_entropy_decomposition_determinant) aeval_injective).1, inner_symm_normed_cone_structure,
      convex_finset_sum_and_digit_independence.inner_bary_indep hind (loc_implies_of_construction support_subset_x.1) (W_Z_satisfies_predicate support_subset_x.1) ((W_Z_satisfies_predicate proper_action_indep.1.1).mono h_meas_shifted_pair)
        (hy.mono (independent_family_measure.indep_left L X₀)), inner_symm_normed_cone_structure]
  have habs := cross_inner_product_approx y (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair (shifted_pair B U) fun o => B₂ o + g (shifted_pair B U o)))
    (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair (shifted_pair B U) M))
  have hsq : √(H e) ≤ √(Real.binEntropy (((q₀ ^ m : ℕ) : ℝ) / Q)) := Real.sqrt_le_sqrt hH
  have hn := norm_nonneg_normed_cone_structure_3 y
  have h3 : norm_from_origin y * dist (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair (shifted_pair B U) fun o => B₂ o + g (shifted_pair B U o)))
      (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair (shifted_pair B U) M)) ≤
      2 * norm_from_origin y * √(Real.binEntropy (((q₀ ^ m : ℕ) : ℝ) / Q)) :=
    calc _ ≤ norm_from_origin y * (2 * √(Real.binEntropy (((q₀ ^ m : ℕ) : ℝ) / Q))) :=
          mul_le_mul_of_nonneg_left (hdist.trans (by linarith)) hn
      _ = _ := by ring
  rw [invariance_under_group_shift w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair B U) B₂ g]
  have h1 := (abs_le.mp habs).2
  linarith

end spectral_character_approximation.jacobian_chart_compatibility_lifting.crt_entropy_invariance
