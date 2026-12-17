import Mathlib
import Proofs.analytic_cover_properties

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ideal_geometry_conjectures.F.nonvanishing_growth_bounds

open Filter Topology

theorem base_B_nonvanishing (B M : ℤ) (ps_val_galois : M < B) :
    ∀ (p : ℕ) (γ : Fin p → ℤ), (∀ j, |γ j| ≤ M) → γ ≠ 0 → ∑ j, γ j * B ^ (j : ℕ) ≠ 0 := by
  intro p
  induction p with
  | zero => intro γ _ h; exact absurd (Subsingleton.elim γ 0) h
  | succ p ih =>
    intro γ hb h0 hs
    rw [Fin.sum_univ_succ] at hs
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ] at hs
    have h_prod_bound : ∑ i : Fin p, γ i.succ * (B ^ (i : ℕ) * B) =
        B * ∑ i : Fin p, γ i.succ * B ^ (i : ℕ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [h_prod_bound] at hs
    have omega1_relation : 0 ≤ M := (abs_nonneg _).trans (hb 0)
    have hB0 : 0 < B := by linarith
    have hdvd : B ∣ γ 0 := ⟨-(∑ i : Fin p, γ i.succ * B ^ (i : ℕ)), by rw [mul_neg]; linarith⟩
    have hg0 : γ 0 = 0 := Int.eq_zero_of_abs_lt_dvd hdvd ((hb 0).trans_lt ps_val_galois)
    have hr : ∑ i : Fin p, γ i.succ * B ^ (i : ℕ) = 0 := by
      rw [hg0, zero_add] at hs
      rcases mul_eq_zero.mp hs with h | h
      · exact absurd h hB0.ne'
      · exact h
    refine ih (fun i => γ i.succ) (fun i => hb _) ?_ hr
    intro hz
    apply h0
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact hg0
    · exact congrFun hz i

theorem iterate_next (p M : ℕ) (v : Fin p → ℝ) :
    ∃ i : ℕ, i ≤ (2 * M + 1) ^ p ∧ ∀ γ : Fin p → ℤ, γ ≠ 0 → (∀ j, |γ j| ≤ (M : ℤ)) →
      (M : ℝ) ≤ |∑ j, (γ j : ℝ) * (v j - 3 * M * ((i : ℝ) + 1) * ((M : ℝ) + 1) ^ (j : ℕ))| := by
  by_contra hcon
  push Not at hcon
  have h' : ∀ i : Fin ((2 * M + 1) ^ p + 1), ∃ γ : Fin p → ℤ, γ ≠ 0 ∧ (∀ j, |γ j| ≤ (M : ℤ)) ∧
      |∑ j, (γ j : ℝ) * (v j - 3 * M * (((i : ℕ) : ℝ) + 1) * ((M : ℝ) + 1) ^ (j : ℕ))| < M :=
    fun i => hcon i (Nat.lt_succ_iff.mp i.isLt)
  choose G h_min_spec approx_comap_prop h_valuation_lt_one_4 using h'
  have hcard : (Fintype.piFinset fun _ : Fin p => Finset.Icc (-(M : ℤ)) M).card <
      (Finset.univ : Finset (Fin ((2 * M + 1) ^ p + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin, Fintype.card_piFinset, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Int.card_Icc]
    have : ((M : ℤ) + 1 - -(M : ℤ)).toNat = 2 * M + 1 := by omega
    rw [this]; omega
  have hmaps : ∀ a ∈ (Finset.univ : Finset (Fin ((2 * M + 1) ^ p + 1))),
      G a ∈ (Fintype.piFinset fun _ : Fin p => Finset.Icc (-(M : ℤ)) M) := by
    intro a _
    rw [Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_Icc]
    exact abs_le.mp (approx_comap_prop a j)
  obtain ⟨i, -, i', -, kernel_nonzero, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have main_hypothesis_chain_two_unconditional := h_valuation_lt_one_4 i
  have h_applied_9 := h_valuation_lt_one_4 i'
  rw [← heq] at h_applied_9
  have hsplit : ∀ x : ℝ, ∑ j, ((G i) j : ℝ) * (v j - 3 * M * x * ((M : ℝ) + 1) ^ (j : ℕ)) =
      ∑ j, ((G i) j : ℝ) * v j - 3 * M * x * ∑ j, ((G i) j : ℝ) * ((M : ℝ) + 1) ^ (j : ℕ) := by
    intro x
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsplit] at main_hypothesis_chain_two_unconditional h_applied_9
  have degree_shifted_map : (∑ j, (G i) j * ((M : ℤ) + 1) ^ (j : ℕ)) ≠ 0 :=
    base_B_nonvanishing ((M : ℤ) + 1) M (by omega) p (G i) (approx_comap_prop i) (h_min_spec i)
  have hg1 : (1 : ℝ) ≤ |∑ j, ((G i) j : ℝ) * ((M : ℝ) + 1) ^ (j : ℕ)| := by
    have hc : ∑ j, ((G i) j : ℝ) * ((M : ℝ) + 1) ^ (j : ℕ) =
        ((∑ j, (G i) j * ((M : ℤ) + 1) ^ (j : ℕ) : ℤ) : ℝ) := by push_cast; rfl
    rw [hc]
    exact_mod_cast Int.one_le_abs degree_shifted_map
  have hii : (1 : ℝ) ≤ |((i : ℕ) : ℝ) - ((i' : ℕ) : ℝ)| := by
    have h1 : (i : ℕ) ≠ (i' : ℕ) := fun h => kernel_nonzero (Fin.ext h)
    have hz : ((i : ℕ) : ℤ) - ((i' : ℕ) : ℤ) ≠ 0 := by omega
    have := Int.one_le_abs hz
    exact_mod_cast this
  have hM : (0 : ℝ) < M := lt_of_le_of_lt (abs_nonneg _) main_hypothesis_chain_two_unconditional
  set a := ∑ j, ((G i) j : ℝ) * v j
  set g := ∑ j, ((G i) j : ℝ) * ((M : ℝ) + 1) ^ (j : ℕ)
  set d := ((i : ℕ) : ℝ) - ((i' : ℕ) : ℝ)
  have e : 3 * M * d * g = (a - 3 * M * (((i' : ℕ) : ℝ) + 1) * g) -
      (a - 3 * M * (((i : ℕ) : ℝ) + 1) * g) := by simp only [d]; ring
  have key : |3 * M * d * g| < 2 * M := by
    rw [e, abs_lt]
    have h1 := abs_lt.mp main_hypothesis_chain_two_unconditional
    have h2 := abs_lt.mp h_applied_9
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have h3 : |3 * (M : ℝ) * d * g| = 3 * M * |d| * |g| := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
      abs_of_nonneg hM.le]
  rw [h3] at key
  have h4 : (1 : ℝ) ≤ |d| * |g| := by nlinarith [abs_nonneg d, abs_nonneg g]
  have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 3 * M)
  nlinarith

noncomputable def frobenius_endomorphism_exists (p k : ℕ) : ℝ := 3 * k * ((2 * (k : ℝ) + 1) ^ p + 1) * ((k : ℝ) + 1) ^ p

theorem repred_exists_nat_decomposition (p : ℕ) (L : ℕ → ℝ) (hL : Tendsto L ideal_geometry_conjectures.F.graded_data_structure atTop) :
    ∃ M : ℕ → ℕ, (∀ var_index_eq : ℕ, ∀ᶠ m in ideal_geometry_conjectures.F.graded_data_structure, var_index_eq ≤ M m) ∧
      ∀ᶠ m in ideal_geometry_conjectures.F.graded_data_structure, frobenius_endomorphism_exists p (M m) ≤ L m := by
  classical
  refine ⟨fun m => Nat.findGreatest (fun k => (k : ℝ) ≤ L m ∧ frobenius_endomorphism_exists p k ≤ L m) ⌊L m⌋₊, ?_, ?_⟩
  · intro var_index_eq
    filter_upwards [tendsto_atTop.1 hL (max (var_index_eq : ℝ) (frobenius_endomorphism_exists p var_index_eq))] with m hm
    exact Nat.le_findGreatest (Nat.le_floor ((le_max_left _ _).trans hm))
      ⟨(le_max_left _ _).trans hm, (le_max_right _ _).trans hm⟩
  · filter_upwards [tendsto_atTop.1 hL (max (0 : ℝ) (frobenius_endomorphism_exists p 0))] with m hm
    have h0 : ((0 : ℕ) : ℝ) ≤ L m ∧ frobenius_endomorphism_exists p 0 ≤ L m :=
      ⟨by simpa using (le_max_left _ _).trans hm, (le_max_right _ _).trans hm⟩
    exact (Nat.findGreatest_spec (P := fun k => (k : ℝ) ≤ L m ∧ frobenius_endomorphism_exists p k ≤ L m)
      (Nat.zero_le ⌊L m⌋₊) h0).2

end ideal_geometry_conjectures.F.nonvanishing_growth_bounds

namespace ideal_geometry_conjectures.F

open Filter Topology

theorem F_property_holds : ideal_geometry_conjectures.F.zmod_two := by
  intro T hT p v
  have hL : Tendsto (fun m => Real.log (T m)) graded_data_structure atTop := Real.tendsto_log_atTop.comp hT
  obtain ⟨M, h_nat_decomp, h_nat_decomp_2⟩ := ideal_geometry_conjectures.F.nonvanishing_growth_bounds.repred_exists_nat_decomposition p _ hL
  choose I h_choose_witness_3 module_morphism_id using fun (k : ℕ) (w : Fin p → ℝ) => ideal_geometry_conjectures.F.nonvanishing_growth_bounds.iterate_next p k w
  refine ⟨fun m j => 3 * (M m : ℝ) * ((I (M m) (v m) : ℝ) + 1) * ((M m : ℝ) + 1) ^ (j : ℕ),
    ?_, ?_, ?_⟩
  · intro j
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [h_nat_decomp ⌈b⌉₊] with m hm
    have hb : b ≤ (M m : ℝ) := (Nat.le_ceil b).trans (by exact_mod_cast hm)
    have omega1_relation : (0 : ℝ) ≤ M m := Nat.cast_nonneg _
    have h1 : (1 : ℝ) ≤ (I (M m) (v m) : ℝ) + 1 := by
      have := Nat.cast_nonneg (α := ℝ) (I (M m) (v m)); linarith
    have h2 : (1 : ℝ) ≤ ((M m : ℝ) + 1) ^ (j : ℕ) := one_le_pow₀ (by linarith)
    have h3 : 3 * (M m : ℝ) * 1 * 1 ≤
        3 * (M m : ℝ) * ((I (M m) (v m) : ℝ) + 1) * ((M m : ℝ) + 1) ^ (j : ℕ) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 zero_le_one
      positivity
    show b ≤ 3 * (M m : ℝ) * ((I (M m) (v m) : ℝ) + 1) * ((M m : ℝ) + 1) ^ (j : ℕ)
    linarith
  · filter_upwards [h_nat_decomp_2] with m hm j
    have omega1_relation : (0 : ℝ) ≤ M m := Nat.cast_nonneg _
    have hI : (I (M m) (v m) : ℝ) + 1 ≤ (2 * (M m : ℝ) + 1) ^ p + 1 := by
      have : (I (M m) (v m) : ℝ) ≤ (2 * (M m : ℝ) + 1) ^ p := by exact_mod_cast h_choose_witness_3 (M m) (v m)
      linarith
    have house_pow_le_pow_house : ((M m : ℝ) + 1) ^ (j : ℕ) ≤ ((M m : ℝ) + 1) ^ p :=
      pow_le_pow_right₀ (by linarith) j.isLt.le
    have : 3 * (M m : ℝ) * ((I (M m) (v m) : ℝ) + 1) * ((M m : ℝ) + 1) ^ (j : ℕ) ≤
        ideal_geometry_conjectures.F.nonvanishing_growth_bounds.frobenius_endomorphism_exists p (M m) := by
      unfold ideal_geometry_conjectures.F.nonvanishing_growth_bounds.frobenius_endomorphism_exists
      apply mul_le_mul (mul_le_mul_of_nonneg_left hI (by positivity)) house_pow_le_pow_house (by positivity)
      positivity
    show 3 * (M m : ℝ) * ((I (M m) (v m) : ℝ) + 1) * ((M m : ℝ) + 1) ^ (j : ℕ) ≤ Real.log (T m)
    linarith
  · intro γ hγ
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [h_nat_decomp (max (Finset.univ.sup fun j => (γ j).natAbs) ⌈b⌉₊)] with m hm
    have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ j, |γ j| ≤ (M m : ℤ) := by
      intro j
      rw [Int.abs_eq_natAbs]
      exact_mod_cast (Finset.le_sup (f := fun j => (γ j).natAbs) (Finset.mem_univ j)).trans
        ((le_max_left _ _).trans hm)
    have hg := module_morphism_id (M m) (v m) γ hγ homogeneous_poly_eval_bound_galois_valuation_analytic_structure
    have hb : b ≤ (M m : ℝ) :=
      (Nat.le_ceil b).trans (by exact_mod_cast (le_max_right _ _).trans hm)
    show b ≤ |∑ j, (γ j : ℝ) *
      (v m j - 3 * (M m : ℝ) * ((I (M m) (v m) : ℝ) + 1) * ((M m : ℝ) + 1) ^ (j : ℕ))|
    linarith

end ideal_geometry_conjectures.F
