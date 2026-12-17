import Proofs.seminorm_closure_implications
import Proofs.exponentiation_growth_estimates

noncomputable section

open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.hahn_series_coefficient_bounds
open coefficient_bundle ex_iterate_growth_estimates

private def build_index_finset (g : ℕ) (S : Finset ℕ) (B : ℕ) : Finset (ℕ × ℕ × ℕ × ℤ) :=
  ((full_index_range g).image fun q => (0, q.1, 0, q.2)) ∪
  (((Finset.range (4 * g + 2) ×ˢ Finset.range (4 * g + 2)).filter fun p => p.1 ∉ S ∧ p.2 ∉ S).image
    fun p => (1, p.1, p.2, 0)) ∪
  (((Finset.range (2 * g) ×ˢ S).filter fun p => p.1 < p.2).image fun p => (2, p.1, p.2, 0)) ∪
  (((Finset.range (2 * g)).filter fun h => h ∉ S).image fun h => (3, h, 0, 0)) ∪
  ((Finset.range (4 * g + 2) ×ˢ Finset.range (4 * g + 2) ×ˢ Finset.Icc (-(B : ℤ)) B).image
    fun p => (4, p.1, p.2.1, p.2.2))

private theorem index_finset_card_bound {g : ℕ} {S : Finset ℕ} (hS : schwarz_condition g S) {B : ℕ}
    (hB : (4 * g + 2) ^ 2 ≤ B) : (build_index_finset g S B).card ≤ 5 * ((4 * g + 2) ^ 2 * (2 * B + 1)) := by
  have hsq : 4 * g + 2 ≤ (4 * g + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hM : (4 * g + 2) ^ 2 ≤ (4 * g + 2) ^ 2 * (2 * B + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have h0 : ((full_index_range g).image fun q => ((0 : ℕ), q.1, (0 : ℕ), q.2)).card ≤
      (4 * g + 2) ^ 2 * (2 * B + 1) := by
    refine Finset.card_image_le.trans ?_
    have e : ((4 * (g : ℤ) + 2) ^ 2 + 1 - -(2 * (g : ℤ))) = (((4 * g + 2) ^ 2 + 2 * g + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    simp only [full_index_range, Finset.card_product, Finset.card_range, Int.card_Icc, e, Int.toNat_natCast]
    calc (4 * g + 2) * ((4 * g + 2) ^ 2 + 2 * g + 1) ≤ (4 * g + 2) * (2 * B + 1) :=
          Nat.mul_le_mul_left _ (by omega)
      _ ≤ (4 * g + 2) * (4 * g + 2) * (2 * B + 1) :=
          Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega))
      _ = (4 * g + 2) ^ 2 * (2 * B + 1) := by ring
  have h1 : (((Finset.range (4 * g + 2) ×ˢ Finset.range (4 * g + 2)).filter fun p => p.1 ∉ S ∧ p.2 ∉ S).image
      fun p => ((1 : ℕ), p.1, p.2, (0 : ℤ))).card ≤ (4 * g + 2) ^ 2 * (2 * B + 1) := by
    refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
    simp only [Finset.card_product, Finset.card_range]
    rw [← pow_two]
    exact hM
  have h2 : (((Finset.range (2 * g) ×ˢ S).filter fun p => p.1 < p.2).image
      fun p => ((2 : ℕ), p.1, p.2, (0 : ℤ))).card ≤ (4 * g + 2) ^ 2 * (2 * B + 1) := by
    refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
    simp only [Finset.card_product, Finset.card_range, hS.1]
    nlinarith
  have h3 : (((Finset.range (2 * g)).filter fun h => h ∉ S).image
      fun h => ((3 : ℕ), h, (0 : ℕ), (0 : ℤ))).card ≤ (4 * g + 2) ^ 2 * (2 * B + 1) := by
    refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
    simp only [Finset.card_range]
    omega
  have h4 : ((Finset.range (4 * g + 2) ×ˢ Finset.range (4 * g + 2) ×ˢ Finset.Icc (-(B : ℤ)) B).image
      fun p => ((4 : ℕ), p.1, p.2.1, p.2.2)).card ≤ (4 * g + 2) ^ 2 * (2 * B + 1) := by
    refine Finset.card_image_le.trans ?_
    have e : ((B : ℤ) + 1 - -(B : ℤ)) = ((2 * B + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    simp only [Finset.card_product, Finset.card_range, Int.card_Icc, e, Int.toNat_natCast]
    rw [pow_two, mul_assoc]
  unfold build_index_finset
  refine (Finset.card_union_le _ _).trans ?_
  refine (Nat.add_le_add_right ((Finset.card_union_le _ _).trans (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)) _).trans ?_
  omega

private theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (h : bounded_height_number_field_structure a P) (hab : a ≤ b) :
    bounded_height_number_field_structure b P :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right two_pos hab)⟩

variable {R : Type} [CommRing R] {g : ℕ}

private def evaluate_coefficient_expression (C : step_function_structure_matrix_step_filtration_foundations R g) (x : ℕ × ℤ → R) (ω : ℕ × ℕ × ℕ × ℤ) : R :=
  if ω.1 = 0 then C.c ω.2.1 ω.2.2.2 - x (ω.2.1, ω.2.2.2)
  else if ω.1 = 1 then (C.f ω.2.1).coeff (-(ω.2.2.1 : ℤ)) - if ω.2.2.1 = ω.2.1 then 1 else 0
  else if ω.1 = 2 then (C.f ω.2.1).coeff (-(ω.2.2.1 : ℤ))
  else if ω.1 = 3 then (C.f (C.top + 2 * g - ω.2.1)).coeff (-(C.top : ℤ))
  else (C.epsilon_index ω.2.1 ω.2.2.1).coeff ω.2.2.2

private theorem coefficient_vanishing_and_bound (h_alg_indep_basis : seminorm_closure_properties) (ν : RingSeminorm R) (hν : ν 1 ≤ 1) (hg : 0 < g) (S : Finset ℕ)
    (hS : schwarz_condition g S) (C : step_function_structure_matrix_step_filtration_foundations R g) (hCS : C.cardinality_delta_norm_bounds = S) (x : ℕ × ℤ → R) (hx : ∀ p, ν (x p) ≤ 2)
    (hf : ∀ j, bounded_by_m ν (ex^[20 * (g + j + 1)] g) (C.f j)) :
    (∀ i ≤ 4 * g + 1, ∀ j ≤ 4 * g + 1, ∀ n < -(aux_def_g g : ℤ), (C.epsilon_index i j).coeff n = 0) ∧
    ∀ ω ∈ build_index_finset g S (aux_def_g g), ν (evaluate_coefficient_expression C x ω) ≤ 2 ^ (ex (aux_def_g g) + 1) := by
  obtain ⟨-, hy, hsum, -, -⟩ := h_alg_indep_basis R ν hν
  have rational_in_zmultiples_implies_zero : ∀ j ≤ 8 * g + 2, bounded_by_m ν (ex^[20 * (9 * g + 3)] g) (C.f j) := fun j hj =>
    (hy _ _ (hf j)).1 _ (iterate_ex_monotone_hahn_series_coefficients_and_embeddings_3 g (by omega))
  have hsq : (4 * g + 2) ^ 2 ≤ ex^[20 * (9 * g + 3)] g := iterate_ex_lower_bound g
  have hB : aux_def_g g = 8 * ex (ex (ex^[20 * (9 * g + 3)] g)) := rfl
  rw [hB]
  generalize ex^[20 * (9 * g + 3)] g = s0 at rational_in_zmultiples_implies_zero hsq ⊢
  have quad_eq_three_q : 2 * s0 + 1 ≤ ex s0 := linear_le_ex s0
  have h_mem_divisor_ideal_prod : 2 * ex s0 + 1 ≤ ex (ex s0) := linear_le_ex _
  have h_iterate_bound_8 : ex s0 ≤ ex (8 * ex (ex s0)) := exponentiation_is_monotone_hahn_series_coefficients_and_embeddings (by omega)
  have h1B : 1 ≤ ex (8 * ex (ex s0)) := by have := linear_le_ex (8 * ex (ex s0)); omega
  generalize hb_applied : ex (8 * ex (ex s0)) = eB at h_iterate_bound_8 h1B ⊢
  generalize h_ex_eq : ex (ex s0) = s2 at h_mem_divisor_ideal_prod hb_applied ⊢
  have H_product_rule : ∀ i ≤ 4 * g + 1, ∀ j ≤ 4 * g + 1, bounded_by_m ν (ex s0) (C.f i * C.f j) := fun i hi j hj =>
    (hy _ _ ((hy _ _ (rational_in_zmultiples_implies_zero i (by omega))).2.2.2.2.1 _ (rational_in_zmultiples_implies_zero j (by omega)))).1 _ quad_eq_three_q
  have hpc : ∀ i ≤ 4 * g + 1, ∀ j ≤ 4 * g + 1, ∀ l : ℕ, ν ((C.f i * C.f j).coeff (-(l : ℤ))) ≤ 2 ^ s2 :=
    fun i hi j hj l => h_ex_eq ▸ (hy _ _ (H_product_rule i hi j hj)).2.2.2.2.2 _ (by omega)
  have hcard : 8 * g + 3 ≤ 2 ^ (2 * s2) := by
    have h1 : s2 < 2 ^ s2 := Nat.lt_two_pow_self
    have h2 : 2 ^ s2 ≤ 2 ^ (2 * s2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    nlinarith
  have h_prod_bound : ∀ i ≤ 4 * g + 1, ∀ j ≤ 4 * g + 1, bounded_by_m ν (8 * s2) (C.epsilon_index i j) := by
    intro i hi j hj
    have log_height_bound : ∀ l ∈ Finset.range (8 * g + 3),
        bounded_by_m ν (2 * s2) ((C.f i * C.f j).coeff (-(l : ℤ)) • C.f l) := fun l hl =>
      (hy _ _ ((hy _ _ (rational_in_zmultiples_implies_zero l (by simp at hl; omega))).1 s2 (by omega))).2.2.2.1 _ (hpc i hi j hj l)
    have hS2 := hsum ℕ (Finset.range (8 * g + 3)) _ (2 * s2) (by simpa using hcard) log_height_bound
    have hP : bounded_by_m ν (4 * s2) (C.f i * C.f j) := (hy _ _ (H_product_rule i hi j hj)).1 _ (by omega)
    have hN : bounded_by_m ν (4 * s2) (-∑ l ∈ Finset.range (8 * g + 3), (C.f i * C.f j).coeff (-(l : ℤ)) • C.f l) := by
      have := (hy _ _ hS2).2.1
      rwa [show 2 * (2 * s2) = 4 * s2 by ring] at this
    have h2 := hsum (Fin 2) Finset.univ ![C.f i * C.f j, -∑ l ∈ Finset.range (8 * g + 3),
      (C.f i * C.f j).coeff (-(l : ℤ)) • C.f l] (4 * s2)
      (by simp; exact le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ 4 * s2)))
      (by
        intro k _
        fin_cases k
        · exact hP
        · exact hN)
    have : 2 * (4 * s2) = 8 * s2 := by ring
    rw [this, Fin.sum_univ_two] at h2
    simpa [step_function_structure_matrix_step_filtration_foundations.epsilon_index, sub_eq_add_neg] using h2
  refine ⟨fun i hi j hj n hn => (h_prod_bound i hi j hj).1 n (by exact_mod_cast hn), ?_⟩
  have h2B : (2 : ℝ) ≤ 2 ^ eB := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ eB := pow_le_pow_right₀ (by norm_num) h1B
  have co_intertwining : ∀ j ≤ 4 * g + 1, ∀ n : ℤ, n ≤ s0 → ν ((C.f j).coeff n) ≤ 2 ^ eB :=
    fun j hj n hn => ((hy _ _ (rational_in_zmultiples_implies_zero j (by omega))).2.2.2.2.2 n hn).trans
      (pow_le_pow_right₀ (by norm_num) h_iterate_bound_8)
  have house_pow_le_pow_house : (2 : ℝ) ^ (eB + 1) = 2 ^ eB + 2 ^ eB := by
    ring
  have htop : C.top < 2 * g := by
    unfold step_function_structure_matrix_step_filtration_foundations.top
    rw [Finset.sup_lt_iff (by simp; omega)]
    intro i hi
    exact (hS.2 i (hCS ▸ hi)).2
  intro ω hω
  simp only [build_index_finset, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range, Finset.mem_Icc, full_index_range] at hω
  rcases hω with (((⟨q, ⟨integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one⟩, rfl⟩ | ⟨p, ⟨⟨hp1, hp2⟩, -⟩, rfl⟩) | ⟨p, ⟨⟨hp1, -⟩, hp3⟩, rfl⟩) |
    ⟨h, ⟨hh, -⟩, rfl⟩) | ⟨p, ⟨hp1, hp2, hp3⟩, rfl⟩
  · simp only [evaluate_coefficient_expression, ite_true]
    refine (map_sub_le_add ν _ _).trans ?_
    rw [house_pow_le_pow_house]
    gcongr
    · exact co_intertwining _ (by omega) _ (by
      have h : (4 * (g : ℤ) + 2) ^ 2 ≤ (s0 : ℤ) := by exact_mod_cast hsq
      have : (0 : ℤ) ≤ q.1 := by positivity
      linarith [norm_inv_two_rat_le_one.2])
    · exact (hx _).trans h2B
  · simp only [evaluate_coefficient_expression, show (1 : ℕ) ≠ 0 from one_ne_zero, ite_false, ite_true]
    refine (map_sub_le_add ν _ _).trans ?_
    rw [house_pow_le_pow_house]
    gcongr
    · exact co_intertwining _ (by omega) _ (by omega)
    · split_ifs
      · exact hν.trans (by linarith)
      · rw [map_zero]; positivity
  · simp only [evaluate_coefficient_expression, show (2 : ℕ) ≠ 0 from by norm_num, show (2 : ℕ) ≠ 1 from by norm_num, ite_false,
      ite_true]
    exact (co_intertwining _ (by omega) _ (by omega)).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  · simp only [evaluate_coefficient_expression, show (3 : ℕ) ≠ 0 from by norm_num, show (3 : ℕ) ≠ 1 from by norm_num,
      show (3 : ℕ) ≠ 2 from by norm_num, ite_false, ite_true]
    exact (co_intertwining _ (by omega) _ (by omega)).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  · simp only [evaluate_coefficient_expression, show (4 : ℕ) ≠ 0 from by norm_num, show (4 : ℕ) ≠ 1 from by norm_num,
      show (4 : ℕ) ≠ 2 from by norm_num, show (4 : ℕ) ≠ 3 from by norm_num, ite_false]
    exact ((hy _ _ (h_prod_bound _ (by omega) _ (by omega))).2.2.2.2.2 _ (by exact_mod_cast hp3.2)).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))

private def hahn_series_ring_homomorphism_map {K : Type} [CommRing K] (ρ : R →+* K) : R⸨X⸩ →+* K⸨X⸩ where
  toFun y := y.map ρ
  map_one' := HahnSeries.map_one ρ.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul (ρ : R →ₙ+* K)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

private theorem hahn_series_map_ring_hom_apply_hahn_series_coefficient_bounds {K : Type} [CommRing K] (ρ : R →+* K) (y : R⸨X⸩) :
    hahn_series_ring_homomorphism_map ρ y = y.map ρ := rfl

private theorem hahn_series_map_smul_hahn_series_coefficient_bounds {K : Type} [CommRing K] (ρ : R →+* K) (a : R) (y : R⸨X⸩) :
    hahn_series_ring_homomorphism_map ρ (a • y) = ρ a • hahn_series_ring_homomorphism_map ρ y := by
  ext n
  simp [hahn_series_map_ring_hom_apply_hahn_series_coefficient_bounds]

private theorem matrix_map_commutes_with_entry {K : Type} [CommRing K] (C : step_function_structure_matrix_step_filtration_foundations R g) (ρ : R →+* K) (i j : ℕ) :
    (C.map ρ).epsilon_index i j = (C.epsilon_index i j).map ρ := by
  have hc : ∀ n, ((C.f i).map ρ * (C.f j).map ρ).coeff n = ρ ((C.f i * C.f j).coeff n) := fun n => by
    rw [← hahn_series_map_ring_hom_apply_hahn_series_coefficient_bounds, ← hahn_series_map_ring_hom_apply_hahn_series_coefficient_bounds, ← map_mul, hahn_series_map_ring_hom_apply_hahn_series_coefficient_bounds, HahnSeries.map_coeff]
  show (C.f i).map ρ * (C.f j).map ρ - ∑ l ∈ Finset.range (8 * g + 3),
      ((C.f i).map ρ * (C.f j).map ρ).coeff (-(l : ℤ)) • (C.f l).map ρ = _
  conv_rhs => rw [step_function_structure_matrix_step_filtration_foundations.epsilon_index, ← hahn_series_map_ring_hom_apply_hahn_series_coefficient_bounds, map_sub, map_sum, map_mul]
  simp only [hahn_series_map_smul_hahn_series_coefficient_bounds]
  simp only [hahn_series_map_ring_hom_apply_hahn_series_coefficient_bounds, hc]

private theorem hahn_series_product_vanishing_hahn_series_coefficient_bounds {K : Type} [CommRing K] {y z : K⸨X⸩} {a b : ℤ}
    (hy : ∀ n < a, y.coeff n = 0) (hz : ∀ n < b, z.coeff n = 0) : ∀ n < a + b, (y * z).coeff n = 0 := by
  intro n hn
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun nat_log_eval hij => ?_
  simp only [Finset.mem_antidiagonal, HahnSeries.mem_support] at hij
  rcases lt_or_ge nat_log_eval.1 a with h | h
  · rw [hy _ h, zero_mul]
  · rw [hz _ (by omega), mul_zero]

private theorem coefficients_vanish_beyond_bound (main_structure_prop_2 : main_structure_prop) {K : Type} [Field K] (C : step_function_structure_matrix_step_filtration_foundations K g) (hV : C.good_hypotheses) (hE : C.global_zeta_properties)
    {i j : ℕ} (hi : i ≤ 4 * g + 1) (hj : j ≤ 4 * g + 1) : C.epsilon_index i j = 0 := by
  have ideal_restriction_norm_bound : ∀ k : ℕ, ∀ n < -(k : ℤ), (C.f k).coeff n = 0 := fun k n hn => by
    have := hE k (n + k) (by omega)
    simpa [step_function_structure_matrix_step_filtration_foundations.c] using this
  have hmem : C.f i * C.f j ∈ C.ring :=
    C.ring.mul_mem (Algebra.subset_adjoin (Set.mem_range_self i)) (Algebra.subset_adjoin (Set.mem_range_self j))
  have exp_nilpotent_intertiner := ((main_structure_prop_2.ring_span_char K g C hV).1 _).1 hmem
  have H_product_rule := hahn_series_product_vanishing_hahn_series_coefficient_bounds (ideal_restriction_norm_bound i) (ideal_restriction_norm_bound j)
  unfold step_function_structure_matrix_step_filtration_foundations.epsilon_index
  rw [sub_eq_zero]
  conv_lhs => rw [exp_nilpotent_intertiner]
  apply finsum_eq_sum_of_support_subset
  intro l hl
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra h
  apply hl
  show (C.f i * C.f j).coeff (-(l : ℤ)) • C.f l = 0
  rw [H_product_rule _ (by omega), zero_smul]

private theorem vanishing_iff_existence_of_specialization (main_structure_prop_2 : main_structure_prop) (h_equivariant_perm : hydra_growth_complexity_bounds) (h_symplectic_invariance : bounded_coefficient_extraction) {L : Type} [Field L]
    (hg : 0 < g) {S : Finset ℕ} (hS : schwarz_condition g S) (C : step_function_structure_matrix_step_filtration_foundations R g) (hCS : C.cardinality_delta_norm_bounds = S) (x : ℕ × ℤ → R) (ρ : R →+* L)
    (hT : (C.map ρ).chain_structure)
    (hu : ∀ C' : step_function_structure_matrix_step_filtration_foundations L g, C'.good_hypotheses → C'.sub_equiv_mapped_inductive → C'.cardinality_delta_norm_bounds = S → (∀ p ∈ full_index_range g, C'.c p.1 p.2 = ρ (x p)) →
      C.map ρ = C')
    (ideal_restriction_norm_bound : ∀ i ≤ 4 * g + 1, ∀ j ≤ 4 * g + 1, ∀ n < -(aux_def_g g : ℤ), (C.epsilon_index i j).coeff n = 0) :
    (∀ ω ∈ build_index_finset g S (aux_def_g g), ρ (evaluate_coefficient_expression C x ω) = 0) ↔
      ∃ C' : step_function_structure_matrix_step_filtration_foundations L g, C'.period_matrix_structure S ∧ ∀ p ∈ full_index_range g, C'.c p.1 p.2 = ρ (x p) := by
  classical
  have hDf : ∀ j n, ((C.map ρ).f j).coeff n = ρ ((C.f j).coeff n) := fun j n => by simp [step_function_structure_matrix_step_filtration_foundations.map]
  have hc : ∀ j w, (C.map ρ).c j w = ρ (C.c j w) := fun j w => hDf j _
  have norm_quotient_ge_one : ∀ i j n, ((C.map ρ).epsilon_index i j).coeff n = ρ ((C.epsilon_index i j).coeff n) := fun i j n => by
    rw [matrix_map_commutes_with_entry]; simp
  have h_valuation_bound_4 : (C.map ρ).cardinality_delta_norm_bounds = S := hCS
  have m0 : ∀ q ∈ full_index_range g, ((0, q.1, 0, q.2) : ℕ × ℕ × ℕ × ℤ) ∈ build_index_finset g S (aux_def_g g) :=
    fun q hq => by
      unfold build_index_finset
      refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ ?_)))
      exact Finset.mem_image_of_mem _ hq
  have m1 : ∀ j < 4 * g + 2, ∀ i < 4 * g + 2, j ∉ S → i ∉ S →
      ((1, j, i, 0) : ℕ × ℕ × ℕ × ℤ) ∈ build_index_finset g S (aux_def_g g) := fun j hj i hi h_mem_filter_10 hiS => by
    unfold build_index_finset
    refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ ?_)))
    exact Finset.mem_image.2 ⟨(j, i), by simp [hj, hi, h_mem_filter_10, hiS], rfl⟩
  have double_poly_map : ∀ j < 2 * g, ∀ i ∈ S, j < i →
      ((2, j, i, 0) : ℕ × ℕ × ℕ × ℤ) ∈ build_index_finset g S (aux_def_g g) := fun j hj i hiS hji => by
    unfold build_index_finset
    refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
    exact Finset.mem_image.2 ⟨(j, i), by simp [hj, hiS, hji], rfl⟩
  have implication_chain_7 : ∀ k < 2 * g, k ∉ S → ((3, k, 0, 0) : ℕ × ℕ × ℕ × ℤ) ∈ build_index_finset g S (aux_def_g g) :=
    fun k hk h_local_property => by
      unfold build_index_finset
      refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      exact Finset.mem_image.2 ⟨k, by simp [hk, h_local_property], rfl⟩
  have galois_division_valuation : ∀ i < 4 * g + 2, ∀ j < 4 * g + 2, ∀ n : ℤ, -(aux_def_g g : ℤ) ≤ n → n ≤ aux_def_g g →
      ((4, i, j, n) : ℕ × ℕ × ℕ × ℤ) ∈ build_index_finset g S (aux_def_g g) := fun i hi j hj n hn1 hn2 => by
    unfold build_index_finset
    refine Finset.mem_union_right _ ?_
    exact Finset.mem_image.2 ⟨(i, j, n), by simp [hi, hj, hn1, hn2], rfl⟩
  have v0 : ∀ a b, evaluate_coefficient_expression C x ((0, a, 0, b) : ℕ × ℕ × ℕ × ℤ) = C.c a b - x (a, b) := fun a b => by
    simp [evaluate_coefficient_expression]
  have v1 : ∀ j i, evaluate_coefficient_expression C x ((1, j, i, 0) : ℕ × ℕ × ℕ × ℤ) =
      (C.f j).coeff (-(i : ℤ)) - if i = j then 1 else 0 := fun j i => by simp [evaluate_coefficient_expression]
  have v2 : ∀ j i, evaluate_coefficient_expression C x ((2, j, i, 0) : ℕ × ℕ × ℕ × ℤ) = (C.f j).coeff (-(i : ℤ)) := fun j i => by
    simp [evaluate_coefficient_expression]
  have v3 : ∀ k, evaluate_coefficient_expression C x ((3, k, 0, 0) : ℕ × ℕ × ℕ × ℤ) =
      (C.f (C.top + 2 * g - k)).coeff (-(C.top : ℤ)) := fun k => by simp [evaluate_coefficient_expression]
  have bound_g_by_beta_J : ∀ i j n, evaluate_coefficient_expression C x ((4, i, j, n) : ℕ × ℕ × ℕ × ℤ) = (C.epsilon_index i j).coeff n := fun i j n => by
    simp [evaluate_coefficient_expression]
  constructor
  · intro h
    have h0 : ∀ q ∈ full_index_range g, (C.map ρ).c q.1 q.2 = ρ (x q) := fun q hq => by
      have := h _ (m0 q hq)
      rw [v0, map_sub, sub_eq_zero] at this
      rw [hc]; exact this
    have h1 : ∀ j ≤ 4 * g + 1, ∀ i ≤ 4 * g + 1, j ∉ (C.map ρ).cardinality_delta_norm_bounds → i ∉ (C.map ρ).cardinality_delta_norm_bounds →
        ((C.map ρ).f j).coeff (-(i : ℤ)) = if i = j then 1 else 0 := fun j hj i hi h_mem_filter_10 hiS => by
      rw [h_valuation_bound_4] at h_mem_filter_10 hiS
      have := h _ (m1 j (by omega) i (by omega) h_mem_filter_10 hiS)
      rw [v1, map_sub, sub_eq_zero] at this
      rw [hDf, this]
      split_ifs <;> simp
    have h2 : ∀ j < 2 * g, ∀ i ∈ S, j < i → ((C.map ρ).f j).coeff (-(i : ℤ)) = 0 := fun j hj i hiS hji => by
      have := h _ (double_poly_map j hj i hiS hji)
      rw [v2] at this
      rw [hDf, this]
    have h4 : ∀ i ≤ 4 * g + 1, ∀ j ≤ 4 * g + 1, (C.map ρ).epsilon_index i j = 0 := by
      intro i hi j hj
      by_contra kernel_nonzero
      have add_order_eq_n := h_equivariant_perm L g (C.map ρ) hg hT i hi j hj
      have hB : (ex (ex (4 * g)) : ℤ) ≤ aux_def_g g := by exact_mod_cast ex_ex_le_aux_def_g g
      have hnz : ((C.map ρ).epsilon_index i j).coeff ((C.map ρ).epsilon_index i j).order ≠ 0 :=
        fun h0 => kernel_nonzero (HahnSeries.coeff_order_eq_zero.1 h0)
      set o := ((C.map ρ).epsilon_index i j).order with ho
      apply hnz
      rw [norm_quotient_ge_one]
      rcases lt_or_ge o (-(aux_def_g g : ℤ)) with hl | hl
      · rw [ideal_restriction_norm_bound i hi j hj _ hl, map_zero]
      · have := h _ (galois_division_valuation i (by omega) j (by omega) o hl (by omega))
        rw [bound_g_by_beta_J] at this
        exact this
    have hV : (C.map ρ).good_hypotheses := h_symplectic_invariance L g (C.map ρ) hg (by rw [h_valuation_bound_4]; exact hS) hT h1 h4
    have hE : (C.map ρ).global_zeta_properties := by
      intro j w hw
      by_cases h_partition_prop : j ∈ (C.map ρ).cardinality_delta_norm_bounds
      · rw [step_function_structure_matrix_step_filtration_foundations.c, hV.zero j h_partition_prop]; rfl
      obtain ⟨i, hi⟩ : ∃ i : ℕ, w - (j : ℤ) = -(i : ℤ) := ⟨(j - w).toNat, by omega⟩
      have hji : j < i := by omega
      rw [step_function_structure_matrix_step_filtration_foundations.c, hi]
      by_cases hig : i ∈ (C.map ρ).cardinality_delta_norm_bounds
      · have hiS : i ∈ S := h_valuation_bound_4 ▸ hig
        exact h2 j (by have := (hS.2 i hiS).2; omega) i hiS hji
      · rw [hV.valuation_subring_span_decomposition j h_partition_prop i hig]
        simp [show i ≠ j by omega]
    have hN : (C.map ρ).sub_equiv_mapped_inductive := by
      refine ⟨hT.base.2.2, fun k hk h_k_le_g => ?_⟩
      have := h _ (implication_chain_7 k hk (h_valuation_bound_4 ▸ h_k_le_g))
      rw [v3] at this
      show ((C.map ρ).f (C.top + 2 * g - k)).coeff (-(C.top : ℤ)) = 0
      rw [hDf, this]
    exact ⟨C.map ρ, ⟨hV, hE, hN, h_valuation_bound_4⟩, h0⟩
  · rintro ⟨C', ⟨hV', h_k_exists, hN', hg'⟩, hc'⟩
    have hD := hu C' hV' hN' hg' hc'
    intro ω hω
    simp only [build_index_finset, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range, Finset.mem_Icc] at hω
    rcases hω with ((((⟨q, hq, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨p, hp, rfl⟩)
    · rw [v0, map_sub, ← hc, hD, hc' q hq, sub_self]
    · rw [v1, map_sub, ← hDf, hD, hV'.valuation_subring_span_decomposition _ (by rw [hg']; exact hp.2.1) _ (by rw [hg']; exact hp.2.2)]
      split_ifs <;> simp
    · rw [v2, ← hDf, hD]
      have := h_k_exists p.1 ((p.1 : ℤ) - p.2) (by omega)
      simpa [step_function_structure_matrix_step_filtration_foundations.c] using this
    · rw [v3, ← hDf, show C.top = (C.map ρ).top from rfl, hD]
      exact hN'.2 k hk.1 (by rw [hg']; exact hk.2)
    · rw [bound_g_by_beta_J, ← norm_quotient_ge_one, hD, coefficients_vanish_beyond_bound main_structure_prop_2 C' hV' h_k_exists (by omega) (by omega)]
      rfl

theorem compound_implication_6_hahn_series_coefficient_bounds_2 : compound_implication_6_hahn_series_coefficient_bounds_3 := by
  intro main_structure_prop_2 cone_hypothesis h_alg_indep_basis h_transpose_commute h_equivariant_perm h_symplectic_invariance g N S co hg hS hinj co_intertwining
  classical
  set I : Ideal (MvPolynomial (Option (Fin N)) ℤ) :=
    Ideal.span {MvPolynomial.C (small g : ℤ) * X none - 1} with hI
  let γ : Option (Fin N) → MvPolynomial (Option (Fin N)) ℤ ⧸ I := fun o => Ideal.Quotient.mk I (X o)
  have hγ : ∀ P, aeval γ P = Ideal.Quotient.mk I P := by
    intro P
    have h : (aeval γ : MvPolynomial (Option (Fin N)) ℤ →ₐ[ℤ] _) = Ideal.Quotient.mkₐ ℤ I :=
      MvPolynomial.algHom_ext fun o => by simp [γ]
    rw [h]
    rfl
  have hsurj : Function.Surjective (aeval γ : MvPolynomial (Option (Fin N)) ℤ → _ ⧸ I) := by
    intro a
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨P, hγ P⟩
  have ht : (small g : MvPolynomial (Option (Fin N)) ℤ ⧸ I) * γ none = 1 := by
    have h : MvPolynomial.C (small g : ℤ) * X none - 1 ∈ I := Ideal.subset_span rfl
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, sub_eq_zero] at h
    simpa using h
  let xR : ℕ × ℤ → MvPolynomial (Option (Fin N)) ℤ ⧸ I := fun q =>
    if h : q ∈ Set.range co then γ (some h.choose) else 0
  have hxR : ∀ p, xR (co p) = γ (some p) := by
    intro p
    have h : co p ∈ Set.range co := ⟨p, rfl⟩
    simp only [xR, h, ↓reduceDIte]
    rw [hinj h.choose_spec]
  obtain ⟨C, hCS, is_unit_preserved_under_ring_map, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ := h_transpose_commute _ g S (γ none) xR hg hS ht
  obtain ⟨ν, h_one_le_nu, norm_component, hlift⟩ := cone_hypothesis.1 _ (Option (Fin N)) γ hsurj
  have h_pow_le_one : ∀ p, ν (xR p) ≤ 2 := by
    intro p
    simp only [xR]
    split_ifs
    · exact norm_component _
    · simp
  obtain ⟨ideal_restriction_norm_bound, complex_sign_to_zmod2⟩ := coefficient_vanishing_and_bound h_alg_indep_basis ν h_one_le_nu hg S hS C hCS xR h_pow_le_one (homogeneous_poly_eval_bound_galois_valuation_analytic_structure ν h_one_le_nu (norm_component none) h_pow_le_one)
  set Ω := build_index_finset g S (aux_def_g g)
  have homogeneous_component_id : ∀ n, n ≤ ex n := fun n => by have := linear_le_ex n; omega
  have hcard : Ω.card ≤ tower_exponential_bound_integral_covering_and_lifting g := by
    refine (index_finset_card_bound hS ?_).trans (product_le_target hg)
    refine (iterate_ex_lower_bound g).trans ((homogeneous_component_id _).trans ((homogeneous_component_id _).trans ?_))
    unfold aux_def_g
    omega
  have hQ : ∀ ω, ∃ Q : MvPolynomial (Option (Fin N)) ℤ, ω ∈ Ω →
      bounded_height_number_field_structure (ex (aux_def_g g) + 2) Q ∧ aeval γ Q = evaluate_coefficient_expression C xR ω := by
    intro ω
    by_cases h : ω ∈ Ω
    · obtain ⟨Q, h_q_plus_one_bound, card_lower_bound_3⟩ := hlift _ _ (complex_sign_to_zmod2 ω h)
      exact ⟨Q, fun _ => ⟨h_q_plus_one_bound, card_lower_bound_3⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose Q hQ using hQ
  have hP : ∀ ω, ∃ P : MvPolynomial (Fin N) ℤ, ω ∈ Ω →
      bounded_height_number_field_structure (tower_exponential_bound_integral_covering_and_lifting g) P ∧ ∀ (L : Type) [CommRing L] (x : Fin N → L) (t : L), (small g : L) * t = 1 →
        aeval x P = (small g : L) ^ (ex (aux_def_g g) + 2) * aeval (fun o : Option (Fin N) => o.elim t x) (Q ω) := by
    intro ω
    by_cases h : ω ∈ Ω
    · obtain ⟨P, hP1, hP2⟩ := cone_hypothesis.2 (Fin N) (small g) _ (Q ω) (hQ ω h).1
      exact ⟨P, fun _ => ⟨poly_degree_monotone_algebraic_independence_bounding hP1 (ex_aux_times_small_le_target hg), fun L _ x t ht => hP2 L x t ht⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose P hP using hP
  refine ⟨fun k => if h : k.1 < Ω.card then P (Ω.equivFin.symm ⟨k.1, h⟩) else 0, fun k => ?_, ?_⟩
  · dsimp only
    split_ifs with h
    · exact (hP _ (Ω.equivFin.symm ⟨k.1, h⟩).2).1
    · exact ⟨by simp, by simp⟩
  intro L _ _ x
  have hs : (small g : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hst : (small g : L) * (small g : L)⁻¹ = 1 := mul_inv_cancel₀ hs
  let ρ : (MvPolynomial (Option (Fin N)) ℤ ⧸ I) →+* L :=
    Ideal.Quotient.lift I (aeval fun o : Option (Fin N) => o.elim (small g : L)⁻¹ x).toRingHom (by
      intro a ha
      rw [hI, Ideal.mem_span_singleton'] at ha
      obtain ⟨b, rfl⟩ := ha
      simp [hst])
  have hρ : ∀ F : MvPolynomial (Option (Fin N)) ℤ, ρ (aeval γ F) = aeval (fun o : Option (Fin N) => o.elim (small g : L)⁻¹ x) F := by
    intro F
    rw [hγ]
    rfl
  have h_aeval_zero_26 : ∀ p, ρ (xR (co p)) = x p := by
    intro p
    rw [hxR]
    have h := hρ (X (some p))
    rw [aeval_X, aeval_X] at h
    exact h
  have key : (∀ k : Fin (tower_exponential_bound_integral_covering_and_lifting g), aeval x (if h : k.1 < Ω.card then P (Ω.equivFin.symm ⟨k.1, h⟩) else 0) = 0) ↔
      ∀ ω ∈ Ω, ρ (evaluate_coefficient_expression C xR ω) = 0 := by
    have hω : ∀ ω ∈ Ω, (aeval x (P ω) = 0 ↔ ρ (evaluate_coefficient_expression C xR ω) = 0) := by
      intro ω h
      rw [(hP ω h).2 L x _ hst, ← (hQ ω h).2, hρ, mul_eq_zero]
      simp [hs]
    constructor
    · intro hk ω h
      have hi := (Ω.equivFin ⟨ω, h⟩).2
      have := hk ⟨_, hi.trans_le hcard⟩
      simp only [hi, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply] at this
      exact (hω ω h).1 this
    · intro hk k
      split_ifs with h
      · exact (hω _ (Ω.equivFin.symm ⟨k.1, h⟩).2).2 (hk _ (Ω.equivFin.symm ⟨k.1, h⟩).2)
      · simp
  rw [key, vanishing_iff_existence_of_specialization main_structure_prop_2 h_equivariant_perm h_symplectic_invariance hg hS C hCS xR ρ (is_unit_preserved_under_ring_map L ρ).1
    (fun C' h1 h2 h3 h4 => (is_unit_preserved_under_ring_map L ρ).2 C' inferInstance h1 h2 h3 h4) ideal_restriction_norm_bound]
  constructor
  · rintro ⟨C', hF, hc⟩
    refine ⟨C', hF, funext fun p => ?_⟩
    have hp : co p ∈ full_index_range g := by
      rw [← Finset.mem_coe, ← co_intertwining]
      exact ⟨p, rfl⟩
    simp only [step_function_structure_matrix_step_filtration_foundations.pad_with_one]
    rw [hc _ hp, h_aeval_zero_26]
  · rintro ⟨C', hF, hc⟩
    refine ⟨C', hF, fun q hq => ?_⟩
    obtain ⟨p, rfl⟩ : q ∈ Set.range co := by
      rw [co_intertwining]
      exact hq
    rw [h_aeval_zero_26, ← hc]
    rfl

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.hahn_series_coefficient_bounds
