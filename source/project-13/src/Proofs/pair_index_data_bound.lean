import Proofs.shear_variance_parameters
import Proofs.equidistribution_density

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space Finset

namespace pair_index_matrix_bounds

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {k : ℕ}

theorem distance_bound_agreeing_data [Infinite K] (D D' : matrix_step_filtration_foundations.matrix_step_function_data_structure M k) (b : Fin k)
    (hg : ∀ a ≠ b, D.g a = D'.g a)
    (hz : ∀ a ≠ b, D.z a = D'.z a) {p : K × K} (hp : p ≠ 0) :
    dist (D.mk_step_function_data.ef p) (D'.mk_step_function_data.ef p) ≤ norm_from_origin (D.z b) + norm_from_origin (D'.z b) := by
  classical
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := b.pos; omega⟩
  let drop : matrix_step_filtration_foundations.matrix_step_function_data_structure M (j + 1) → matrix_step_filtration_foundations.matrix_step_function_data_structure M (j + 1) := fun E =>
    { E with z := Function.update E.z b 0, R := Function.update E.R b 0,
             int := fun a => by
               by_cases h : a = b
               · subst h; simpa using lattice_element_bounds_and_evaluations.relation_zero_zero_lattice_element_bounds_and_evaluations
               · simpa [Function.update_of_ne h] using E.int a }
  let epsilon_index : matrix_step_filtration_foundations.matrix_step_function_data_structure M j :=
    { g := D.g ∘ b.succAbove, det := fun v => D.det _,
      reduced_matrix_construction := fun v w h => D.reduced_matrix_construction (b.succAbove_right_injective.ne h),
      z := D.z ∘ b.succAbove, R := D.R ∘ b.succAbove, int := fun v => D.int _ }
  have of_target : ∀ E : matrix_step_filtration_foundations.matrix_step_function_data_structure M (j + 1), dist (E.mk_step_function_data.ef p) ((drop E).mk_step_function_data.ef p) ≤ norm_from_origin (E.z b) :=
      fun E => by
    refine (matrix_step_filtration_foundations.eval_distance_le_sum_of_distances E (drop E) rfl p hp).trans_eq ?_
    rw [Finset.sum_eq_single b (fun a _ ha => by simp [drop, Function.update_of_ne ha]) (by simp)]
    simp [drop, norm_from_origin]
  have left : ∀ E : matrix_step_filtration_foundations.matrix_step_function_data_structure M (j + 1), (∀ a ≠ b, E.g a = D.g a) → (∀ a ≠ b, E.z a = D.z a) →
      (drop E).mk_step_function_data.ef p = epsilon_index.mk_step_function_data.ef p := fun E hE h_k_exists => by
    have := matrix_step_filtration_foundations.scaling_under_embedding_shift epsilon_index (drop E) b.succAboveEmb 0
      (fun v => ⟨1, by simp [drop, epsilon_index, hE _ (b.succAbove_ne v)]⟩)
      (fun v => by simp [drop, epsilon_index, h_k_exists _ (b.succAbove_ne v)])
      (fun w hw => by
        obtain rfl : w = b := by simpa using hw
        simp [drop]) p 1 one_ne_zero
    simpa using this
  have e₁ := left D (fun _ _ => rfl) (fun _ _ => rfl)
  have e₂ := left D' (fun a ha => (hg a ha).symm) (fun a ha => (hz a ha).symm)
  have n₁ := of_target D
  have n₂ := of_target D'
  rw [e₁] at n₁
  rw [e₂] at n₂
  linarith [dist_triangle_right (D.mk_step_function_data.ef p) (D'.mk_step_function_data.ef p) (epsilon_index.mk_step_function_data.ef p)]

def pair_index_to_nat {m' : ℕ} (σ : Fin k → Fin m') (a : Fin k) : ℕ := (finProdFinEquiv (a, σ a) : ℕ) + 1

theorem pair_index_injective {m' : ℕ} (σ : Fin k → Fin m') : Function.Injective (pair_index_to_nat σ) := fun _ _ h =>
  (Prod.mk.inj (finProdFinEquiv.injective (Fin.ext (Nat.succ_injective h)))).1

theorem pair_index_bounded {m' : ℕ} (σ : Fin k → Fin m') (a : Fin k) : 1 ≤ pair_index_to_nat σ a ∧ pair_index_to_nat σ a ≤ k * m' :=
  ⟨Nat.le_add_left 1 _, (finProdFinEquiv (a, σ a)).2⟩

theorem pair_index_update_at_b {m' : ℕ} (σ : Fin k → Fin m') (b : Fin k) (i : Fin m') :
    pair_index_to_nat (Function.update σ b i) b = (finProdFinEquiv (b, i) : ℕ) + 1 := by
  simp [pair_index_to_nat]

theorem pair_index_update_away {m' : ℕ} (σ : Fin k → Fin m') {a b : Fin k} (h : a ≠ b) (i : Fin m') :
    pair_index_to_nat (Function.update σ b i) a = pair_index_to_nat σ a := by
  simp [pair_index_to_nat, Function.update_of_ne h]

variable [CharZero K]

def mk_configured_data (z : ℕ → M.F) {R : ℕ} (hz : ∀ s, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z s) R) (x : Fin k → ℕ)
    (hx : Function.Injective x) :
    matrix_step_filtration_foundations.matrix_step_function_data_structure M k where
  g a := matrix_map_int_to_ring K !![1, -(x a : ℤ); 0, 1]
  det a := by simp [Matrix.det_fin_two]
  reduced_matrix_construction a b h := by simpa [matrix_map_int_to_ring] using (hx.ne h).symm
  z a := z (x a)
  R _ := R
  int a := hz _

theorem sum_bound_for_constructed_data (z : ℕ → M.F) {R : ℕ} (hz : ∀ s, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z s) R) (x : Fin k → ℕ)
    (hx : Function.Injective x) :
    (mk_configured_data z hz x hx).mk_step_function_data.cofinite_limit_distance (mk_configured_data z hz x hx).mk_step_function_data ≤
      ∑ a, inner_product_form (z (x a)) ((mk_configured_data z hz x hx).mk_step_function_data.ef ((x a : K), 1)) := by
  rw [← matrix_step_filtration_foundations.matrix_step_function_data_structure.defect_equals_self_pairing, matrix_step_filtration_foundations.matrix_step_function_data_structure.filtered_ring_structure_witt_verschiebung_filtration]
  have dg := lattice_element_bounds_and_evaluations.cone_val_nonneg (mk_configured_data z hz x hx).mk_step_function_data
  have compose_phi_with_projection : ∀ a, (mk_configured_data z hz x hx).mk_step_function_data.local_energy_density ((mk_configured_data z hz x hx).g a)
      ((mk_configured_data z hz x hx).z a)
      ((mk_configured_data z hz x hx).R a) ≤ inner_product_form (z (x a)) ((mk_configured_data z hz x hx).mk_step_function_data.ef ((x a : K), 1)) :=
          fun a => by
    have := (matrix_step_filtration_foundations.limUnder_bounded_by ((mk_configured_data z hz x hx).det a) (mk_configured_data z hz x hx).mk_step_function_data _ _
      ((mk_configured_data z hz x hx).int a)).2
    have e : (-(mk_configured_data z hz x hx).g a 0 1, (mk_configured_data z hz x hx).g a 0 0) = ((x a : K), 1) := by
      simp [mk_configured_data, matrix_map_int_to_ring]
    rwa [e] at this
  linarith [Finset.sum_le_sum fun a (_ : a ∈ univ) => compose_phi_with_projection a]

theorem real_inequality_with_inverse {k G E r : ℝ} (hk : 0 < k) (h : G - k * E ≤ k * (2 * r ^ 2)) :
    r ^ 2 + k⁻¹ ^ 2 * G - 2 * k⁻¹ * E ≤ r ^ 2 - k⁻¹ ^ 2 * G + 4 * r ^ 2 * k⁻¹ := by
  have indexed_family_evaluation := mul_le_mul_of_nonneg_left h (sq_nonneg k⁻¹)
  have e₁ : k⁻¹ ^ 2 * (G - k * E) = k⁻¹ ^ 2 * G - k⁻¹ * E := by field_simp
  have e₂ : k⁻¹ ^ 2 * (k * (2 * r ^ 2)) = 2 * r ^ 2 * k⁻¹ := by field_simp
  linarith

end pair_index_matrix_bounds

open pair_index_matrix_bounds in
theorem section_main_theorem : pair_index_matrix_bounds := by
  intro K _ _ M k m' R z r hk hm hz hr
  classical
  have : NeZero m' := ⟨by omega⟩
  let D : (Fin k → Fin m') → matrix_step_filtration_foundations.matrix_step_function_data_structure M k := fun σ => mk_configured_data z hz (pair_index_to_nat σ) (pair_index_injective σ)
  let h : (Fin k → Fin m') → ℕ → M.F := fun σ x => (D σ).mk_step_function_data.ef ((x : K), 1)
  let G : (Fin k → Fin m') → ℝ := fun σ => (D σ).mk_step_function_data.cofinite_limit_distance (D σ).mk_step_function_data
  let f : Fin k → (Fin k → Fin m') → ℝ := fun b σ => inner_product_form (z (pair_index_to_nat σ b)) (h σ (pair_index_to_nat σ b))
  let q : (Fin k → Fin m') → Fin k → Fin m' → ℝ := fun σ b i =>
    inner_product_form (z (pair_index_to_nat (Function.update σ b i) b)) (h σ (pair_index_to_nat (Function.update σ b i) b))
  have poly_f : 0 ≤ r := hr 0 ▸ dist_nonneg
  have deg : ∀ σ, G σ ≤ ∑ b, f b σ := fun σ => sum_bound_for_constructed_data z hz (pair_index_to_nat σ) (pair_index_injective σ)
  have move : ∀ σ b i, f b (Function.update σ b i) - q σ b i ≤ 2 * r ^ 2 := fun σ b i => by
    refine (bregman_one_sided_lipschitz _ _ _).trans ?_
    have of_target : dist (h (Function.update σ b i) (pair_index_to_nat (Function.update σ b i) b))
        (h σ (pair_index_to_nat (Function.update σ b i) b)) ≤ r + r :=
      (distance_bound_agreeing_data (D (Function.update σ b i)) (D σ) b
        (fun a ha => by simp [D, mk_configured_data, pair_index_update_away σ ha])
        (fun a ha => by simp [D, mk_configured_data, pair_index_update_away σ ha])
            (lattice_element_bounds_and_evaluations.pair_s_one_ne_zero (K := K) _)).trans_eq
        (congrArg₂ (· + ·) (hr _) (hr _))
    rw [hr]
    nlinarith
  have avg : ∀ σ, (k : ℝ) * (𝔼 s : Fin (k * m'), inner_product_form (z (s + 1)) (h σ (s + 1))) = ∑ b, 𝔼 i,
      q σ b i := fun σ => by
    rw [← Fintype.expect_equiv finProdFinEquiv
        (fun p => inner_product_form (z (finProdFinEquiv p + 1)) (h σ (finProdFinEquiv p + 1)))
      _ (fun _ => rfl), ← univ_product_univ, expect_product]
    have := Fintype.card_mul_expect fun b : Fin k => 𝔼 i, q σ b i
    rw [Fintype.card_fin] at this
    rw [← this]
    simp only [q, pair_index_update_at_b]
  have swap : 𝔼 σ, ∑ b, 𝔼 i, f b (Function.update σ b i) = 𝔼 σ, ∑ b, f b σ := by
    rw [expect_sum_comm, expect_sum_comm]
    exact sum_congr rfl fun b _ => lattice_element_bounds_and_evaluations.expectation_update_swap (f b) b
  have bound : ∀ σ, ∑ b, 𝔼 i, f b (Function.update σ b i) - ∑ b, 𝔼 i, q σ b i ≤ k * (2 * r ^ 2) :=
      fun σ => by
    rw [← sum_sub_distrib]
    calc _ ≤ ∑ _b : Fin k, 2 * r ^ 2 := sum_le_sum fun b _ => by
          rw [← expect_sub_distrib]
          exact expect_le univ_nonempty fun i _ => move σ b i
      _ = k * (2 * r ^ 2) := by simp
  have mean : 𝔼 σ, (G σ - k * 𝔼 s : Fin (k * m'), inner_product_form (z (s + 1)) (h σ (s + 1))) ≤
      k * (2 * r ^ 2) := by
    have le : 𝔼 σ, (G σ - k * 𝔼 s : Fin (k * m'), inner_product_form (z (s + 1)) (h σ (s + 1))) ≤
        𝔼 σ, ((∑ b, f b σ - ∑ b, 𝔼 i, f b (Function.update σ b i)) +
          (∑ b, 𝔼 i, f b (Function.update σ b i) - ∑ b, 𝔼 i, q σ b i)) :=
      expect_le_expect fun σ _ => by rw [avg]; linarith [deg σ]
    have e : 𝔼 σ, (∑ b, f b σ - ∑ b, 𝔼 i, f b (Function.update σ b i)) = 0 := by
      rw [expect_sub_distrib, swap, sub_self]
    rw [expect_add_distrib, e, zero_add] at le
    exact le.trans (expect_le univ_nonempty fun σ _ => bound σ)
  obtain ⟨σ, -, hσ⟩ := exists_le_of_expect_le univ_nonempty mean
  refine ⟨pair_index_to_nat σ, D σ, pair_index_bounded σ, fun a => rfl, fun a => rfl, fun a => rfl, ?_⟩
  have norm : ∀ x : ℕ, norm_from_origin (h σ x) ^ 2 = G σ :=
      fun x => ((D σ).mk_step_function_data.self_cross_ratio_is_square (lattice_element_bounds_and_evaluations.pair_s_one_ne_zero _)).symm
  have term : ∀ s : Fin (k * m'), dist (z (s + 1)) ((k : ℝ≥0)⁻¹ • h σ (s + 1)) ^ 2 =
      r ^ 2 + (k : ℝ)⁻¹ ^ 2 * G σ - 2 * (k : ℝ)⁻¹ * inner_product_form (z (s + 1)) (h σ (s + 1)) := fun s => by
    rw [dist_sq_formula_geodesic_square_embedding, norm_smul_normed_cone_structure, bregman_smul_right, hr, mul_pow, norm]
    push_cast
    ring
  have zero : norm_from_origin ((k : ℝ≥0)⁻¹ • (D σ).mk_step_function_data.ef (0, 1)) ^ 2 = (k : ℝ)⁻¹ ^ 2 * G σ := by
    rw [norm_smul_normed_cone_structure, mul_pow, ← (D σ).mk_step_function_data.self_cross_ratio_is_square (lattice_element_bounds_and_evaluations.pair_s_one_ne_zero _)]
    push_cast
    rfl
  have : NeZero (k * m') := ⟨Nat.mul_ne_zero hk.ne' hm.ne'⟩
  change 𝔼 s : Fin (k * m'), dist (z (s + 1)) ((k : ℝ≥0)⁻¹ • h σ (s + 1)) ^ 2 ≤ _
  rw [expect_congr rfl fun s _ => term s, zero, expect_sub_distrib, expect_add_distrib,
      ← mul_expect,
    ← mul_expect, Fintype.expect_const, Fintype.expect_const, div_eq_mul_inv]
  exact real_inequality_with_inverse (by exact_mod_cast hk) hσ

end bounded_height_framework.E.lattice_approximation_construction

end

end

section

open scoped NNReal
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space
open bounded_height_framework.schanuel_constants_2 (growth_parameters scale_param inv_sq scaled_lambda)

section bracketing_condition
variable {n : ℕ} {q : ℕ → ℕ}

private theorem distinct_bases_unequal {q q' l l' : ℕ} (h : 2 ≤ q) (h' : 2 ≤ q') (kernel_nonzero : q ≠ q') :
    index_shift_fn q l ≠ index_shift_fn q' l' := fun e => by
  have := congrArg Prod.fst e
  simp only [index_shift_fn] at this
  omega

private def construct_boxed_sequence (hq : ∀ i, 2 ≤ q i) (kernel_nonzero : ∀ i < n, q i ≠ q (i + 1)) (idx : ℕ → ℕ) :
    chain_of_boxes n q where
  idx := idx
  box i := Classical.choose (box_existence (hq i) (hq (i + 1))
      (distinct_bases_unequal (l := idx i) (l' := idx (i + 1)) (hq i) (hq (i + 1)) (kernel_nonzero i i.2)))
  two_element_finset i := Classical.choose_spec (box_existence (hq i) (hq (i + 1))
      (distinct_bases_unequal (l := idx i) (l' := idx (i + 1)) (hq i) (hq (i + 1)) (kernel_nonzero i i.2)))

private theorem exists_coloring_avoiding_finite_set (hq : ∀ i, 2 ≤ q i) (kernel_nonzero : ∀ i < n, q i ≠ q (i + 1)) (c : chain_of_boxes n q)
    (I : Finset pair_index_type_entropy_decomposition_determinant) :
    ∃ c' : chain_of_boxes n q, (∀ i < n, c'.idx i = c.idx i) ∧ c'.name n ∉ I := by
  obtain ⟨l, hl⟩ := index_not_in_finite_set (q n) I
  refine ⟨construct_boxed_sequence hq kernel_nonzero fun i => if i < n then c.idx i else l,
      fun i hi => by simp [construct_boxed_sequence, hi], ?_⟩
  simpa [chain_of_boxes.name, construct_boxed_sequence] using hl

private theorem names_in_set_implies_dependence {c : chain_of_boxes n q} {I : Finset pair_index_type_entropy_decomposition_determinant} (h : ∀ i < n, c.name i ∈ I) :
    measurable_wrt (fun ω (i : Fin n) => c.X i ω) (coordinate_projection_probabilistic_independence_bounds I) := fun ω ω' e => funext fun i => by
  have : ω (c.name i) = ω' (c.name i) := congrFun e ⟨c.name i, h i i.2⟩
  simp only [chain_of_boxes.X, single_entry_row, chain_of_boxes.name] at this ⊢
  rw [this]
end bracketing_condition

section section_scope_2
variable [growth_parameters] {A : adelic_structure} {d : entropy_structure A} {n a : ℕ} {s : Sc} {𝒮 : bounded_height_framework.schanuel_constants_2.good_tuple_structure_truncated_gauge_approximation A n 10 s}
  {T : truncation_data a 𝒮}
  {c c' : chain_of_boxes n (size n s)} {I : Finset pair_index_type_entropy_decomposition_determinant} {u : A.M.F} {uo : ∀ p, (𝒮 p).W.M.F} {R B ς e δ : ℝ}

private theorem multi_param_monotonicity (h : galois_descent_data_galois_descent_heights d T c I u uo R B ς e δ) {R' B' h_scaled e' δ' : ℝ} (hR : R ≤ R')
    (hB : B ≤ B')
    (h_mono_2 : ς ≤ h_scaled) (he : e ≤ e') (hδ : δ ≤ δ') : galois_descent_data_galois_descent_heights d T c I u uo R' B' h_scaled e' δ' :=
  ⟨h.rat.mono hR hB, h.mem, h.fix, h.good.mono h_mono_2 fun _ hp =>
      ⟨hp.1.trans he, fun E hE hI => (hp.2 E hE hI).trans hδ⟩⟩

private theorem predicate_preserved_under_coloring_change (h : galois_descent_data_galois_descent_heights d T c I u uo R B ς e δ)
    (hc : ∀ i < n, c'.idx i = c.idx i) :
    galois_descent_data_galois_descent_heights d T c' I u uo R B ς e δ := by
  obtain ⟨rat, mem, fix, good⟩ := h
  refine ⟨rat, fun i hi => ?_, fix, good.mono le_rfl fun p hp => ⟨hp.1, fun E hE hI => ?_⟩⟩
  · simpa only [chain_of_boxes.name, hc i hi] using mem i hi
  · have key : (fun ω (i : Fin n) => E ω i + int_to_zmod_reduction _ (zmod_to_int_lift (c'.X i)) ω) = fun ω i =>
        E ω i + int_to_zmod_reduction _ (zmod_to_int_lift (c.X i)) ω := by
      funext ω i
      simp only [chain_of_boxes.X, hc i i.2]
    have := hp.2 E hE hI
    rw [← key] at this
    exact this

private def bad_approximation_property (d : entropy_structure A) (T : truncation_data a 𝒮) (k : ℕ) : Prop :=
  ∃ (c : chain_of_boxes n (size n s)) (I : Finset pair_index_type_entropy_decomposition_determinant) (u : A.M.F) (uo : ∀ p, (𝒮 p).W.M.F),
    galois_descent_data_galois_descent_heights d T c I u uo (s.lam * scale_param s ^ 2 + 4 * k) (s.lam ^ 2 + k * s.lam ^ 4) (2 * k * s.sc_inv_lam_pow_c 3)
        (1 + 5 * k) (2 * k) ∧
    c.name n ∉ I ∧ norm_from_origin u ^ 2 + k * (galois_action_hom n a s ^ 2 / 2) ≤ (s.lam * scale_param s / 10) ^ 2
end section_scope_2

private theorem real_inequality_chain_lattice_approximation_construction {t l ε n k : ℝ} (ht : 100 ≤ t) (hε : 0 < ε) (epsilon_minus_one_mem : ε ≤ 1)
    (reduction_coordinate_height_dichotomy : t ^ 6 ≤ ε ^ 3 * l)
    (hn1 : 1 ≤ n) (hn : n ≤ t) (transition_matrix_existence : 0 ≤ k) (hk : 50 * ε ^ 2 * k ≤ t ^ 4) :
    4 * k ≤ l * t ^ 2 ∧ l ^ 2 + k * l ^ 4 ≤ l ^ 5 ∧ 46 * l * t ^ 2 ≤ (ε * l / t) ^ 2 ∧ 10 * k + 7 ≤
        ε * l / t ∧
      n * (2 * k * l⁻¹ ^ 3 + 2 * l⁻¹ ^ 3) ≤ ε ∧ 2 * k * l⁻¹ ^ 3 ≤ ε ∧ l⁻¹ ≤ t / 20 := by
  have height_of_finite_family_nonneg : 0 < t := by linarith
  have h_pow_bound : 100 ^ 6 ≤ t ^ 6 := by gcongr
  have hl : 0 < l := by
    by_contra h
    nlinarith [pow_pos hε 3, pow_pos height_of_finite_family_nonneg 6, not_lt.1 h]
  have hε2 : ε ^ 3 * l ≤ ε ^ 2 * l := by nlinarith [pow_pos hε 2]
  have h_phi_expand : ε ^ 2 * l ≤ ε * l := by nlinarith [pow_pos hε 1]
  have l_ne_one : ε * l ≤ l := by nlinarith
  have hP : t ^ 6 ≤ ε ^ 2 * l := reduction_coordinate_height_dichotomy.trans hε2
  have galois_descent_main_group_action_analytic_chart_data : t ^ 4 * t ^ 2 = t ^ 6 := by ring
  have h_square_lower_bound : 100 ^ 2 ≤ t ^ 2 := by gcongr
  have exists_compatible_beta : 50 * t ^ 2 * k ≤ l := by
    have : ε ^ 2 * (50 * t ^ 2 * k) ≤ ε ^ 2 * l := by nlinarith [pow_pos height_of_finite_family_nonneg 2]
    exact le_of_mul_le_mul_left this (by positivity)
  have kl_lower_bound : 2 * k + 2 ≤ l := by nlinarith
  refine ⟨by nlinarith, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have log_4_le_3 : 0 < l ^ 4 := by positivity
    have : l ^ 2 ≤ l ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  · rw [div_pow, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hP hl.le, pow_pos height_of_finite_family_nonneg 4]
  · rw [le_div_iff₀ height_of_finite_family_nonneg]
    have h1 : ε ^ 2 * (10 * k * t) ≤ ε ^ 2 * (ε * l / 5) := by nlinarith [pow_pos height_of_finite_family_nonneg 5]
    have h2 := le_of_mul_le_mul_left h1 (by positivity)
    nlinarith [pow_pos height_of_finite_family_nonneg 5]
  · have e : n * (2 * k * l⁻¹ ^ 3 + 2 * l⁻¹ ^ 3) = n * (2 * k + 2) / l ^ 3 := by field_simp
    rw [e, div_le_iff₀ (by positivity)]
    have : n * (2 * k + 2) ≤ t * l := mul_le_mul hn kl_lower_bound (by linarith) height_of_finite_family_nonneg.le
    have height_eq_one_when_in_ring : t ≤ t ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
    have h_l_ne_one : 1 ≤ l := by nlinarith
    have main_result_with_hypotheses_padic_matrix_lie_algebra : t ≤ ε * l := by linarith
    have hll : l ≤ l ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hll (by positivity : (0 : ℝ) ≤ ε * l)]
  · have e : 2 * k * l⁻¹ ^ 3 = 2 * k / l ^ 3 := by field_simp
    rw [e, div_le_iff₀ (by positivity)]
    nlinarith [pow_pos hl 2]
  · rw [inv_le_iff_one_le_mul₀ hl]
    nlinarith

private theorem bounded_nat_induction {P : ℕ → Prop} {G : Prop} (M : ℕ) (h0 : P 0) (hb : ∀ k, P k → k ≤ M)
    (hs : ∀ k, P k → G ∨ P (k + 1)) : G := by
  have key : ∀ m k, P k → M < k + m → G := by
    intro m
    induction m with
    | zero => intro k hk hlt; exact absurd (hb k hk) (by omega)
    | succ m ih => intro k hk hlt; exact (hs k hk).elim id fun h => ih (k + 1) h (by omega)
  exact key (M + 1) 0 h0 (by omega)

theorem main_covering_inductive_result (h_base_point : index_bound_condition_lattice_approximation_construction) (h_param_constraints : base_parameter_bounds)
    (interp_bounds : interpolation_construction_bounds)
    (h_height_bounds : inductive_step_insert) : base_configuration_exists := by
  intro K A d C n a s _ _ _ 𝒮 T hd hadm
  obtain ⟨-, -, reduction_coordinate_height_dichotomy, -, -, -, log_height_upper_bound_height_bounds_and_monotonicity, nonvanishing_log_representation⟩ := h_param_constraints hadm
  have hT : (10 : ℝ) ^ 6 ≤ scale_param s := (bounded_height_framework.schanuel_constants_2.bound_by_million le_rfl).trans hadm.ok.1
  have height_of_finite_family_nonneg : 0 < scale_param s := by linarith
  have hl : scale_param s ≤ s.lam := by simpa using hadm.ok.power_le_lambda (a := 1) (by have := K.m_plus_four_le_al; omega)
  have left_kernel_of_one_minus_eps : s.lam ^ 5 ≤ s.J := hadm.ok.good_scale_lam_pow_le_J (by have := K.h_be_lower_bound; omega)
  have hJ1 : 1 ≤ s.J := (one_le_pow₀ (by linarith)).trans left_kernel_of_one_minus_eps
  have one_le_j_pow45 : 1 ≤ s.J ^ 45 := one_le_pow₀ hJ1
  have hε0 : 0 < sqrt_expression_nr n a s := pow_pos (inv_pos.2 height_of_finite_family_nonneg) _
  have epsilon_minus_one_mem : sqrt_expression_nr n a s ≤ 1 := pow_le_one₀ (inv_nonneg.2 height_of_finite_family_nonneg.le)
      (inv_le_one_of_one_le₀ (by linarith))
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hadm.order
  have hnt : (n : ℝ) ≤ scale_param s := (bounded_height_framework.schanuel_constants_2.x_le_schanuel_threshold (n : ℝ)).trans hadm.ok.1
  have hti : s.sc_inv_lam_pow_c 3 = s.lam⁻¹ ^ 3 := rfl
  have h_measure_bound_2 : galois_action_hom n a s = sqrt_expression_nr n a s * s.lam / scale_param s := rfl
  have hnum := fun k hk => real_inequality_chain_lattice_approximation_construction (by linarith) hε0 epsilon_minus_one_mem reduction_coordinate_height_dichotomy hn1 hnt (Nat.cast_nonneg k) hk
  have norm_inv_two_rat_le_one : ∀ i, 2 ≤ size n s i := fun i => by show 2 ≤ s.pair_def n 10 ^ _ + 2; omega
  have : ∀ i, NeZero (size n s i) := fun i => ⟨by have := norm_inv_two_rat_le_one i; omega⟩
  have submean_ineq : ∀ i < n, 2 * ((size n s (i + 1) : ℕ) : ℝ) * s.J ^ 45 ≤ size n s i := fun i hi => by
    have e : 3 * n + 51 - i = 3 * n + 51 - (i + 1) + 1 := by omega
    show 2 * (s.S_bound n 10 (3 * n + 51 - (i + 1)) : ℝ) * s.J ^ 45 ≤ s.S_bound n 10 (3 * n + 51 - i)
    rw [e]
    exact log_height_upper_bound_height_bounds_and_monotonicity _
  have reduce_polynomial_identity_to_S : ∀ i < n, ((size n s (i + 1) : ℕ) : ℝ) * s.J ^ 45 ≤ size n s i := fun i hi => by
    have := submean_ineq i hi
    have : (0 : ℝ) ≤ (size n s (i + 1) : ℕ) * s.J ^ 45 := by positivity
    linarith
  have kernel_nonzero : ∀ i < n, size n s i ≠ size n s (i + 1) := fun i hi h => by
    have h1 := submean_ineq i hi
    rw [h] at h1
    have h2 : (2 : ℝ) ≤ size n s (i + 1) := by exact_mod_cast norm_inv_two_rat_le_one (i + 1)
    nlinarith
  have hmono : ∀ i, size n s i ≤ size n s 0 := by
    have hm : Monotone (s.S_bound n 10) := monotone_nat_of_le_succ fun k => by
      have := log_height_upper_bound_height_bounds_and_monotonicity k
      have : (s.S_bound n 10 k : ℝ) ≤ s.S_bound n 10 (k + 1) := by
        nlinarith [(Nat.cast_nonneg (s.S_bound n 10 k) : (0 : ℝ) ≤ _)]
      exact_mod_cast this
    exact fun i => hm (by omega)
  obtain ⟨c₀, -, -⟩ := exists_coloring_avoiding_finite_set norm_inv_two_rat_le_one kernel_nonzero (construct_boxed_sequence norm_inv_two_rat_le_one kernel_nonzero fun _ => 0) ∅
  obtain ⟨c₁, hc₁, avoid_names_result⟩ := exists_coloring_avoiding_finite_set norm_inv_two_rat_le_one kernel_nonzero c₀
      (Finset.univ.image fun i : Fin n => c₀.name i)
  set I₁ := Finset.univ.image fun i : Fin n => c₀.name i
  have mem₁ : ∀ i < n, c₁.name i ∈ I₁ := fun i hi => by
    simp only [chain_of_boxes.name, hc₁ i hi]
    exact Finset.mem_image.2 ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩
  set Z := fun ω (i : Fin n) => c₁.X i ω
  have morphism_evaluation_at_points : Loc Z := (independent_family_measure.reindex_is_local I₁).pair_is_dependent (names_in_set_implies_dependence mem₁)
  have hH : H Z ≤ scale_param s ^ 2 / 400 := by
    refine (measure_minkowski_constructions.equidistribution_zeta_properties.local_constant_entropy_bound morphism_evaluation_at_points).trans ?_
    have hQ : (Fintype.card (∀ i : Fin n, ZMod (size n s i)) : ℝ) ≤ (size n s 0 : ℝ) ^ n := by
      rw [Fintype.card_pi]
      simp only [ZMod.card]
      have : ∏ i : Fin n, size n s i ≤ size n s 0 ^ n := by
        simpa using Finset.prod_le_pow_card Finset.univ (fun i : Fin n => size n s i)
            (size n s 0) fun i _ => hmono i
      exact_mod_cast this
    calc Real.log (Fintype.card (∀ i : Fin n, ZMod (size n s i))) ≤
          Real.log ((size n s 0 : ℝ) ^ n) :=
          Real.log_le_log (Nat.cast_pos.2 Fintype.card_pos) hQ
      _ = n * Real.log (size n s 0) := Real.log_pow _ _
      _ ≤ scale_param s ^ 2 / 400 := by linarith
  obtain ⟨C', rfl, homogeneous_form_eval_diophantine_approximation_main_2⟩ := bounded_height_framework.schanuel_constants_2.local_height_approximation hd 1 (by have := K.h_be_lower_bound; omega)
  obtain ⟨w, hw, h_aeval_eq_map⟩ := bounded_height_framework.schanuel_constants_2.sc_filter_eventually_iff.1 homogeneous_form_eval_diophantine_approximation_main_2 s hadm.ok Z morphism_evaluation_at_points (by nlinarith)
  set ℓ := epsilon_bound_lo (inv_sq s) s.s_eq_lam
  have hlo : (ℓ : ℝ) ≤ s.lam := by
    have : (0 : ℝ) ≤ inv_sq s := by unfold inv_sq; positivity
    have h_mem_cast : ((s.s_eq_lam : ℝ≥0) : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith)
    show ((lo (inv_sq s) s.s_eq_lam).toNNReal : ℝ) ≤ s.lam
    rw [Real.coe_toNNReal', lo, h_mem_cast]
    exact max_le (by nlinarith) (by linarith)
  have hF : norm_from_origin (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant Z) ≤ scale_param s / 20 :=
    (abs_le_of_sq_le_sq' (by rw [gaussian_variance_eq_entropy morphism_evaluation_at_points]; nlinarith) (by positivity)).2
  have start : bad_approximation_property d T 0 := by
    obtain ⟨-, -, -, -, -, -, hinv⟩ := hnum 0 (by simp; positivity)
    refine ⟨c₁, I₁, ℓ • w, fun p => ℓ • kernel_quotient_path_construction (𝒮 p).W Z, ⟨?_, mem₁, fun p g hg => ?_, ?_⟩, ?_, ?_⟩
    · refine (hw.smul hd ℓ).mono ?_ ?_ <;> push_cast <;> nlinarith [ℓ.2]
    · rw [smul_comm, (satisfies_probabilistic_independence_bounds_2 morphism_evaluation_at_points).mono (names_in_set_implies_dependence mem₁) g hg]
    · refine almost_every_def.ramsey_of_always (by simp) fun p => ⟨?_, ?_⟩
      · rw [adelic_structure.proj_smul_x, dense_embedding_data.map_preserves_nnneg_smul, dense_embedding_data.map_commutes_with_locus _ morphism_evaluation_at_points, ← projection_of_limit_equals_limit_of_restriction p.1 morphism_evaluation_at_points, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure]
        have h1 := (map_is_lipschitz_one_lattice_configuration_box_element p.1 w _).trans h_aeval_eq_map
        have h2 : s.lam * s.sc_inv_lam_pow_c 1 = 1 := by
          rw [Sc.sc_inv_lam_pow_c, pow_one, mul_inv_cancel₀ (by linarith)]
        push_cast
        nlinarith [ℓ.2, dist_nonneg (x := A.fiber_map_x p.1 w) (y := A.fiber_map_x p.1 (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant Z))]
      · have := interp_bounds (T.low p) c₁ (h_base_point hadm p).1
            (h_base_point hadm p).2.1 reduce_polynomial_identity_to_S norm_inv_two_rat_le_one mem₁
        convert this using 2
        simp
    · exact avoid_names_result
    · have hw' : norm_from_origin w ≤ scale_param s / 20 + s.sc_inv_lam_pow_c 1 := by
        have : norm_from_origin w ≤ norm_from_origin (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant Z) + dist w (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant Z) :=
          (dist_triangle w (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant Z) 0).trans_eq (add_comm _ _)
        linarith
      have h1 : s.sc_inv_lam_pow_c 1 ≤ scale_param s / 20 := by simpa [Sc.sc_inv_lam_pow_c] using hinv
      have h3 : norm_from_origin (ℓ • w) ≤ s.lam * scale_param s / 10 := by
        rw [norm_smul_normed_cone_structure]
        nlinarith [ℓ.2, norm_nonneg_normed_cone_structure_2 w]
      have h4 := pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_2 _) h3 2
      push_cast
      linarith
  have bound : ∀ k, bad_approximation_property d T k → 50 * sqrt_expression_nr n a s ^ 2 * k ≤ scale_param s ^ 4 := by
    rintro k ⟨c, I, u, uo, -, -, hN⟩
    have h1 : (k : ℝ) * (galois_action_hom n a s ^ 2 / 2) * (100 * scale_param s ^ 2) ≤
        (s.lam * scale_param s / 10) ^ 2 * (100 * scale_param s ^ 2) :=
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (norm_from_origin u)]) (by positivity)
    have h2 : (k : ℝ) * (galois_action_hom n a s ^ 2 / 2) * (100 * scale_param s ^ 2) =
        50 * sqrt_expression_nr n a s ^ 2 * k * s.lam ^ 2 := by
      rw [h_measure_bound_2]; field_simp; ring
    have h3 : (s.lam * scale_param s / 10) ^ 2 * (100 * scale_param s ^ 2) = scale_param s ^ 4 * s.lam ^ 2 := by ring
    rw [h2, h3] at h1
    exact le_of_mul_le_mul_right h1 (pow_pos (by linarith) 2)
  refine bounded_nat_induction ⌊scale_param s ^ 4 / (50 * sqrt_expression_nr n a s ^ 2)⌋₊ start
      (fun k hk => Nat.le_floor ?_) fun k hk => ?_
  · rw [le_div_iff₀ (by positivity)]
    linarith [bound k hk]
  obtain ⟨c, I, u, uo, hS, approximation_bound, hN⟩ := hk
  obtain ⟨hR, hB, hΨ, hτ, h_mono_2, h_num_bound, -⟩ := hnum k (bound k ⟨c, I, u, uo, hS, approximation_bound, hN⟩)
  rw [← h_measure_bound_2] at hΨ hτ
  rw [← hti] at h_mono_2 h_num_bound
  have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_red : norm_from_origin u ≤ 3 / 2 * s.lam * scale_param s := by
    have h2 : norm_from_origin u ^ 2 ≤ (s.lam * scale_param s / 10) ^ 2 := by
      nlinarith [mul_nonneg transition_matrix_existence (sq_nonneg (galois_action_hom n a s))]
    have h3 := mul_pos (by linarith : 0 < s.lam) height_of_finite_family_nonneg
    have := (abs_le_of_sq_le_sq' h2 (by linarith)).2
    linarith
  choose Ψ u' h_witness_7 hst h_frobenius_defect_eq hper using h_height_bounds T hd hadm hS (by linarith)
      (by linarith) h_red approximation_bound
  by_cases h_det_norm_lower_bound : ∃ i, galois_action_hom n a s ^ 2 < Ψ i
  · right
    obtain ⟨i, hi⟩ := h_det_norm_lower_bound
    obtain ⟨c', hc', h_avoid_finite⟩ := exists_coloring_avoiding_finite_set norm_inv_two_rat_le_one kernel_nonzero c (insert (c.name n) I)
    refine ⟨c', insert (c.name n) I, u' i, h_witness_7 i,
      predicate_preserved_under_coloring_change (multi_param_monotonicity (hst i) ?_ ?_ ?_ ?_ ?_) hc', h_avoid_finite, ?_⟩ <;> push_cast
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith [h_frobenius_defect_eq i]
  · left
    have h_j_bound_2 : ∀ i, Ψ i ≤ galois_action_hom n a s ^ 2 := fun i => not_lt.1 fun h => h_det_norm_lower_bound ⟨i, h⟩
    have g_nonzero_tau : 0 ≤ galois_action_hom n a s := by linarith
    refine ⟨c, I, u, uo, multi_param_monotonicity hS (by linarith) (by linarith) h_num_bound (by linarith)
        (by linarith), approximation_bound,
      (almost_every_def.almost_every_finite_intersection hper).mono h_mono_2 fun p hp i => (hp i).trans ?_⟩
    have := (Real.sqrt_le_sqrt (h_j_bound_2 i)).trans_eq (Real.sqrt_sq g_nonzero_tau)
    linarith

end bounded_height_framework.E.lattice_approximation_construction

end

end
