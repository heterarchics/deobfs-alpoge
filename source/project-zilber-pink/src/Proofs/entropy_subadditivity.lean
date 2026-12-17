module
public import Proofs.prime_factorization_bounds
import Proofs.step_function_degree_bounds

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant
open normed_smul_metric_space

theorem entropy_structure.entropy_subadditivity_bound_entropy_decomposition_determinant_3 {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) {ι : Type} [Fintype ι] {s : ι → Finset Nat.Primes}
    (hs : Pairwise fun a a' => Disjoint (s a) (s a')) (n : ι → ∀ ℓ, A.X ℓ) (hn : ∀ a ℓ, (A.pl ℓ).atom_2 (n a ℓ) = 0)
    {y z : A.M.F} {ρ : ℕ} (successor_x : A.finite_step_range_condition y) (frobenius_lift_degree_bound_result : A.finite_step_range_condition z) (hy : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ρ) (hz : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z ρ) :
    d.joint_deficiency y z ≤ d.D y + d.D z - d.D (y ⊞₂ z) - ∑ a,
      (∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b y (n a ℓ) + ∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b z (n a ℓ) -
        ∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b (y ⊞₂ z) (n a ℓ)) := by
  classical
  have my := bounded_at_one_iff.2 hy
  have lifting_with_ring_hom := bounded_at_one_iff.2 hz
  have main_existence_theorem_integral_closure_transcendental_adjoin : ∀ a, ∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b y (n a ℓ) +
      ∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b z (n a ℓ) - ∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b (y ⊞₂ z) (n a ℓ) ≤
      ∑ ℓ ∈ s a, Real.log ℓ * A.vec_single_of_vanishing ℓ y z := fun a => by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun ℓ _ => ?_
    have hb := d.bilinear_form_subadditivity_height_and_prime_bounds one_pos successor_x frobenius_lift_degree_bound_result my lifting_with_ring_hom ℓ (n a ℓ) (hn a ℓ)
    have hl : 0 ≤ Real.log (ℓ : ℕ) := Real.log_natCast_nonneg _
    nlinarith
  have disjoint_spans_preserved : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint s := fun a _ a' _ h => hs h
  have tot := (d.summable_log_bilinear one_pos successor_x frobenius_lift_degree_bound_result my lifting_with_ring_hom).sum_le_tsum (Finset.univ.biUnion s) fun ℓ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (matroid_structure_entropy_decomposition_determinant_3.nonneg_three_step_matrix_construction_2 ℓ y z)
  rw [Finset.sum_biUnion disjoint_spans_preserved] at tot
  have := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => main_existence_theorem_integral_closure_transcendental_adjoin a
  simp only [entropy_structure.joint_deficiency]
  linarith

namespace measure_minkowski_constructions

def transcendental_witness.prime_count_in_range : transcendental_witness → ℕ → Finset Nat.Primes
  | .fin u, i => mirror_pair_structure.support_function_set (u i)
  | .inf _, _ => ∅
def transcendental_witness.finite_indicator : transcendental_witness → ℝ
  | .fin _ => 1
  | .inf _ => 0

theorem transcendental_witness.places_are_coprime.coprime_prime_sets_disjoint {R : ultrafilter_growth_data} : ∀ {𝔭 𝔮 : transcendental_witness}, 𝔭.places_are_coprime R 𝔮 →
    ∀ᶠ i in (R.U : Filter ℕ), Disjoint (𝔭.prime_count_in_range i) (𝔮.prime_count_in_range i)
  | .fin _, .fin _, hd => hd.mono fun i hi => by
      simp only [transcendental_witness.prime_count_in_range]
      rw [Finset.disjoint_left]
      intro ℓ h1 h2
      exact Finset.disjoint_left.1 (Nat.Coprime.disjoint_primeFactors hi) (mirror_pair_structure.prime_divisor_iff_mem_prime_factors.1 h1)
        (mirror_pair_structure.prime_divisor_iff_mem_prime_factors.1 h2)
  | .fin _, .inf _, _ => .of_forall fun _ => by simp [transcendental_witness.prime_count_in_range]
  | .inf _, _, _ => .of_forall fun _ => by simp [transcendental_witness.prime_count_in_range]

namespace mirror_pair_structure
variable {R : ultrafilter_growth_data} (S : mirror_pair_structure R)

theorem tendsto_log_prime_sum : ∀ {𝔭 : transcendental_witness}, 𝔭.base_change_data R → ∀ p : (S.valuation_subring_from_prime_ideal_valuation_galois_descent 𝔭).B, ∃ n : S.family_of_points,
    (∀ i ℓ, (S.A.pl ℓ).atom_2 (n i ℓ) = 0) ∧ ∀ (x : S.X) y, S.structure_lt_m y x.1 → Tendsto (fun i =>
      (∑ ℓ ∈ 𝔭.prime_count_in_range i, Real.log ℓ * (S.A.pl ℓ).b (y i) (n i ℓ)) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (𝔭.finite_indicator * (𝔭.depth R * (S.valuation_subring_from_prime_ideal_valuation_galois_descent 𝔭).eval_right_branch x p)))
  | .fin u, h, p => by
    obtain ⟨n, hn, rfl⟩ := (S.finite_case_property h).surj p
    refine ⟨n, hn.1, fun x y hy => ?_⟩
    simpa [transcendental_witness.finite_indicator, transcendental_witness.prime_count_in_range] using S.rescale_log_to_J h ((S.finite_case_property h).tendsto_condition x y n hy hn)
  | .inf _, _, _ => ⟨fun _ ℓ => (S.A.pl ℓ).nonunit_iff_valuation_lt_one 0, fun _ ℓ => ((S.A.pl ℓ).g_lipschitz_and_bilinear_bound 0 0).2.1,
      fun _ _ _ => by simp [transcendental_witness.finite_indicator, transcendental_witness.prime_count_in_range]⟩

variable {S} {x z : S.X} {y y' : ℕ → S.A.M.F} {c : ℕ} {E : ℕ → ℝ} {e : ℝ}

theorem limit_nonnegativity (hy : S.structure_lt_m y x.1) (hy' : S.structure_lt_m y' z.1) (hc : 1 ≤ c)
    (int : ∀ i, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y i) (c * S.lam i)) (pair_snd_has_int_bound : ∀ i, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y' i) (c * S.lam i))
    (hE : ∀ᶠ i in (R.U : Filter ℕ), S.d.joint_deficiency (y i) (y' i) ≤ E i)
    (he : Tendsto (fun i => E i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 e)) : 0 ≤ e := by
  have low : ∀ᶠ i in (R.U : Filter ℕ),
      -(2 * S.c₀ * (c : ℝ) ^ 2 * (R.J i)⁻¹) ≤ E i / ((S.lam i : ℝ) ^ 2 * R.J i) := by
    filter_upwards [hE, S.lam_and_J_eventually_ge_one] with i hi ⟨hl, left_kernel_of_one_minus_eps⟩
    have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
    have hr : (1 : ℝ) ≤ ((c * S.lam i : ℕ) : ℝ) := by push_cast; nlinarith
    have box := S.hA.box (y i) (y' i) 1 _ one_pos hr (hy.1.fin i) (hy'.1.fin i)
      (bounded_at_one_iff.2 (int i)) (bounded_at_one_iff.2 (pair_snd_has_int_bound i))
    push_cast at box hr
    rw [div_one] at box
    have nonvanishing_log_representation : Real.log (2 * (c * S.lam i)) ≤ 2 * (c * S.lam i) :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have c0 := S.hA.nonneg
    have bound : -(2 * S.c₀ * (c * S.lam i) ^ 2) ≤ E i := by
      nlinarith [mul_le_mul_of_nonneg_left nonvanishing_log_representation
        (mul_nonneg c0 (by linarith : (0 : ℝ) ≤ c * S.lam i))]
    have pos : 0 < (S.lam i : ℝ) ^ 2 * R.J i := mul_pos (pow_pos (by linarith) 2) (by linarith)
    rw [le_div_iff₀ pos]
    have : -(2 * S.c₀ * (c : ℝ) ^ 2 * (R.J i)⁻¹) * ((S.lam i : ℝ) ^ 2 * R.J i) =
        -(2 * S.c₀ * (c * S.lam i) ^ 2) := by field_simp
    linarith
  have zero : Tendsto (fun i => -(2 * S.c₀ * (c : ℝ) ^ 2 * (R.J i)⁻¹)) (R.U : Filter ℕ) (𝓝 0) := by
    simpa using (((R.left_kernel_of_one_minus_eps.mono_left R.hU).inv_tendsto_atTop).const_mul (2 * S.c₀ * (c : ℝ) ^ 2)).neg
  exact le_of_tendsto_of_tendsto zero he low

theorem depth_weighted_subadditivity {𝔭 : transcendental_witness} (h : 𝔭.base_change_data R) {u} (hu : 𝔭 = .inf u) (p : (S.valuation_subring_from_prime_ideal_valuation_galois_descent 𝔭).B)
    (hy : S.structure_lt_m y x.1) (hy' : S.structure_lt_m y' z.1)
    (int : ∀ i, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y i) (c * S.lam i)) (pair_snd_has_int_bound : ∀ i, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y' i) (c * S.lam i))
    (hE : ∀ᶠ i in (R.U : Filter ℕ), S.d.joint_deficiency (y i) (y' i) ≤ E i)
    (he : Tendsto (fun i => E i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 e)) :
    𝔭.depth R * ((S.valuation_subring_from_prime_ideal_valuation_galois_descent 𝔭).eval_right_branch x p + (S.valuation_subring_from_prime_ideal_valuation_galois_descent 𝔭).eval_right_branch z p - (S.valuation_subring_from_prime_ideal_valuation_galois_descent 𝔭).eval_right_branch (x ⊞ z) p) ≤ e := by
  subst hu
  have finrank_pos_4 : 0 < (transcendental_witness.inf u).depth R := h.2.2 u rfl
  have lim := S.rescale_J_to_log h finrank_pos_4 he
  have val_power_bound : (S.valuation_subring_from_prime_ideal_valuation_galois_descent (.inf u)).eval_right_branch x p + (S.valuation_subring_from_prime_ideal_valuation_galois_descent (.inf u)).eval_right_branch z p -
      (S.valuation_subring_from_prime_ideal_valuation_galois_descent (.inf u)).eval_right_branch (x ⊞ z) p ≤ e / (transcendental_witness.inf u).depth R := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have ev := lim.eventually (gt_mem_nhds (lt_add_of_pos_right (e / (transcendental_witness.inf u).depth R) hε))
    have hb := (S.inf_valuation_property h).col x z y y' c (e / (transcendental_witness.inf u).depth R + ε) hy hy' ?_ p
    · linarith
    filter_upwards [hE, ev, h.log_u_eventually_positive_measure_minkowski_constructions_3, S.lam_and_J_eventually_ge_one] with i hi homogeneous_form_eval_diophantine_approximation_main_2 nonvanishing_log_representation hs
    refine ⟨int i, pair_snd_has_int_bound i, hi.trans ?_⟩
    have pos : 0 < (S.lam i : ℝ) ^ 2 * Real.log ((transcendental_witness.inf u).u i) :=
      mul_pos (pow_pos (by linarith [hs.1]) 2) nonvanishing_log_representation
    exact ((div_lt_iff₀ pos).1 homogeneous_form_eval_diophantine_approximation_main_2).le
  calc _ ≤ (transcendental_witness.inf u).depth R * (e / (transcendental_witness.inf u).depth R) := mul_le_mul_of_nonneg_left val_power_bound finrank_pos_4.le
    _ = e := by field_simp

theorem pairwise_sum_bound_witness_weighted_valuation {ι : Type} [Fintype ι] {𝔭 : ι → transcendental_witness} (hd : Pairwise fun a a' => (𝔭 a).places_are_coprime R (𝔭 a'))
    (f : ι → ℝ) {e : ℝ} (h₀ : 0 ≤ e) (h₁ : ∀ a u, 𝔭 a = .inf u → f a ≤ e) :
    ∑ a, f a ≤ e + ∑ a, (𝔭 a).finite_indicator * f a := by
  classical
  by_cases hex : ∃ a₀ u₀, 𝔭 a₀ = .inf u₀
  ·
    obtain ⟨a₀, u₀, h₀'⟩ := hex
    have pt : ∀ a, f a ≤ (𝔭 a).finite_indicator * f a + if a = a₀ then e else 0 := fun a => by
      split_ifs with ha
      · rw [ha, h₀']
        simp only [transcendental_witness.finite_indicator, zero_mul, zero_add]
        exact h₁ a₀ u₀ h₀'
      · have hd' : (𝔭 a).places_are_coprime R (𝔭 a₀) := hd ha
        rw [h₀'] at hd'
        cases hp : 𝔭 a with
        | fin u => simp [transcendental_witness.finite_indicator]
        | inf u =>
          rw [hp] at hd'
          exact (hd' : False).elim
    calc ∑ a, f a ≤ ∑ a, ((𝔭 a).finite_indicator * f a + if a = a₀ then e else 0) :=
          Finset.sum_le_sum fun a _ => pt a
      _ = e + ∑ a, (𝔭 a).finite_indicator * f a := by simp [Finset.sum_add_distrib, add_comm]
  ·
    push Not at hex
    have one : ∀ a, (𝔭 a).finite_indicator = 1 := fun a => by
      cases hp : 𝔭 a with
      | fin u => rfl
      | inf u => exact (hex a u hp).elim
    simp only [one, one_mul]
    linarith

variable {ι : Type} [Fintype ι] {𝔭 : ι → transcendental_witness} (h : ∀ a, (𝔭 a).base_change_data R)
  (hd : Pairwise fun a a' => (𝔭 a).places_are_coprime R (𝔭 a')) (p : ∀ a, (S.valuation_subring_from_prime_ideal_valuation_galois_descent (𝔭 a)).B)
include h hd

theorem depth_weighted_submodularity_with_membership {a₀ : ℝ≥0} (hx : x ∈ S.bounded_on a₀) (hz : z ∈ S.bounded_on a₀) :
    ∑ a, (𝔭 a).depth R * ((S.valuation_subring_from_prime_ideal_valuation_galois_descent _).eval_right_branch x (p a) + (S.valuation_subring_from_prime_ideal_valuation_galois_descent _).eval_right_branch z (p a) - (S.valuation_subring_from_prime_ideal_valuation_galois_descent _).eval_right_branch (x ⊞ z) (p a)) ≤
      S.D x + S.D z - S.D (x ⊞ z) := by
  classical
  obtain ⟨c, hc, hc1⟩ : ∃ c : ℕ, a₀ ≤ c ∧ 1 ≤ c :=
    ⟨⌈a₀⌉₊ + 1, (Nat.le_ceil a₀).trans (by exact_mod_cast Nat.le_succ _), Nat.le_add_left _ _⟩
  obtain ⟨y, hy, h_bound_97, alg_independent_y⟩ := S.exists_bounded_approximation_witness_weighted_valuation_3 hx hc
  obtain ⟨y', hy', h_step_mean_zero_4, h_approx_bounded⟩ := S.exists_bounded_approximation_witness_weighted_valuation_3 hz hc
  have hb : S.structure_lt_m (fun i => y i ⊞₂ y' i) (x ⊞ z).1 := (mirror_pair_structure.structure_lt_m.box hy hy').1
  choose n quadratic_form_real_part_nonnegativity tendsto_log_sum using fun a => S.tendsto_log_prime_sum (h a) (p a)
  let G : ι → (ℕ → S.A.M.F) → ℕ → ℝ := fun a w i =>
    ∑ ℓ ∈ (𝔭 a).prime_count_in_range i, Real.log ℓ * (S.A.pl ℓ).b (w i) (n a i ℓ)
  let E : ℕ → ℝ := fun i => S.d.D (y i) + S.d.D (y' i) - S.d.D (y i ⊞₂ y' i) -
    ∑ a, (G a y i + G a y' i - G a (fun j => y j ⊞₂ y' j) i)
  have hE : ∀ᶠ i in (R.U : Filter ℕ), S.d.joint_deficiency (y i) (y' i) ≤ E i := by
    have disjoint_spans_preserved : ∀ᶠ i in (R.U : Filter ℕ), ∀ a a', a ≠ a' →
        Disjoint ((𝔭 a).prime_count_in_range i) ((𝔭 a').prime_count_in_range i) := by
      simp only [Filter.eventually_all]
      intro a a' h_idempotent_11
      exact (hd h_idempotent_11).coprime_prime_sets_disjoint
    filter_upwards [disjoint_spans_preserved] with i hi
    exact S.d.entropy_subadditivity_bound_entropy_decomposition_determinant_3 hi (fun a => n a i) (fun a => quadratic_form_real_part_nonnegativity a i) (hy.1.fin i) (hy'.1.fin i)
      (alg_independent_y i) (h_approx_bounded i)
  let f : ι → ℝ := fun a => (𝔭 a).depth R *
    ((S.valuation_subring_from_prime_ideal_valuation_galois_descent _).eval_right_branch x (p a) + (S.valuation_subring_from_prime_ideal_valuation_galois_descent _).eval_right_branch z (p a) - (S.valuation_subring_from_prime_ideal_valuation_galois_descent _).eval_right_branch (x ⊞ z) (p a))
  have lim : Tendsto (fun i => E i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (S.ht y + S.ht y' - S.ht (fun i => y i ⊞₂ y' i) - ∑ a, (𝔭 a).finite_indicator * f a)) := by
    have t1 := (mirror_pair_structure.good_sequence_properties.diameter_over_lambda_sq_J_tendsto_and_nonneg hy.1).1
    have t2 := (mirror_pair_structure.good_sequence_properties.diameter_over_lambda_sq_J_tendsto_and_nonneg hy'.1).1
    have sum_bounded_by_next_growth := (mirror_pair_structure.good_sequence_properties.diameter_over_lambda_sq_J_tendsto_and_nonneg hb.1).1
    have existence_of_torsion_free_subalgebra := tendsto_finsetSum (M := ℝ) Finset.univ fun a (_ : a ∈ Finset.univ) =>
      ((tendsto_log_sum a x y hy).add (tendsto_log_sum a z y' hy')).sub (tendsto_log_sum a (x ⊞ z) _ hb)
    convert ((t1.add t2).sub sum_bounded_by_next_growth).sub existence_of_torsion_free_subalgebra using 2
    · simp only [E, G, sub_div, add_div, Finset.sum_div]
    · congr 1
      exact Finset.sum_congr rfl fun a _ => by simp only [f]; ring
  have e0 := limit_nonnegativity hy hy' hc1 alg_independent_y h_approx_bounded hE lim
  have real := fun a u (hu : 𝔭 a = .inf u) =>
    depth_weighted_subadditivity (h a) hu (p a) hy hy' alg_independent_y h_approx_bounded hE lim
  have tot := pairwise_sum_bound_witness_weighted_valuation hd f e0 real
  have least := S.height_bound_by_D hb
  rw [h_bound_97, h_step_mean_zero_4] at tot
  have key : ∑ a, f a ≤ S.D x + S.D z - S.D (x ⊞ z) := by linarith
  exact key

theorem depth_weighted_submodularity (x z : S.X) :
    ∑ a, (𝔭 a).depth R * ((S.valuation_subring_from_prime_ideal_valuation_galois_descent _).eval_right_branch x (p a) + (S.valuation_subring_from_prime_ideal_valuation_galois_descent _).eval_right_branch z (p a) - (S.valuation_subring_from_prime_ideal_valuation_galois_descent _).eval_right_branch (x ⊞ z) (p a)) ≤
      S.D x + S.D z - S.D (x ⊞ z) := by
  have cast_to_complex := S.trunc_tendsto x
  have cast_vec_int_to_rat := S.trunc_tendsto z
  have h_tendsto_sum : Tendsto (fun t => S.is_rat_trunc t x ⊞ S.is_rat_trunc t z) atTop (𝓝 (x ⊞ z)) :=
    (normed_lattice_class.op_continuous.tendsto (x, z)).comp (f := fun t : ℝ≥0 => (S.is_rat_trunc t x, S.is_rat_trunc t z))
      (cast_to_complex.prodMk_nhds cast_vec_int_to_rat)
  have lim : Tendsto (fun t => ∑ a, (𝔭 a).depth R * ((S.valuation_subring_from_prime_ideal_valuation_galois_descent _).eval_right_branch (S.is_rat_trunc t x) (p a) +
      (S.valuation_subring_from_prime_ideal_valuation_galois_descent _).eval_right_branch (S.is_rat_trunc t z) (p a) - (S.valuation_subring_from_prime_ideal_valuation_galois_descent _).eval_right_branch (S.is_rat_trunc t x ⊞ S.is_rat_trunc t z) (p a))) atTop
      (𝓝 (∑ a, (𝔭 a).depth R * ((S.valuation_subring_from_prime_ideal_valuation_galois_descent _).eval_right_branch x (p a) + (S.valuation_subring_from_prime_ideal_valuation_galois_descent _).eval_right_branch z (p a) -
        (S.valuation_subring_from_prime_ideal_valuation_galois_descent _).eval_right_branch (x ⊞ z) (p a)))) :=
    tendsto_finsetSum _ fun a _ => ((((S.f_prime_additive (h a)).continuous_eval_right_branch_continuity cast_to_complex tendsto_const_nhds).add
      ((S.f_prime_additive (h a)).continuous_eval_right_branch_continuity cast_vec_int_to_rat tendsto_const_nhds)).sub
      ((S.f_prime_additive (h a)).continuous_eval_right_branch_continuity h_tendsto_sum tendsto_const_nhds)).const_mul _
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have rank_lower_semi_continuous := S.D_lower_semicontinuous (x ⊞ z) (S.D (x ⊞ z) - ε) (by linarith)
  refine le_of_tendsto lim ((h_tendsto_sum.eventually rank_lower_semi_continuous).mono fun t ht => ?_)
  have hb := depth_weighted_submodularity_with_membership h hd p (S.in_double_ball t x) (S.in_double_ball t z)
  have := S.trunc_D_le t x
  have := S.trunc_D_le t z
  linarith

end mirror_pair_structure
end measure_minkowski_constructions
end entropy_decomposition_determinant
