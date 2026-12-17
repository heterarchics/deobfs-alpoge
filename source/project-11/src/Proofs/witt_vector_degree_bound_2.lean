import Proofs.place_sum_height_formula
import Proofs.place_norm_sup_properties
section

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open _root_.NumberField

def degree_bound_coeff (n q : ℕ) : ℕ := 2 * (n + 1).factorial * q ^ (n + 2)

private theorem factorial_log_inequality {n q : ℕ} (hn : 1 ≤ n) (hnq : n ≤ q) {h : ℝ} (hh : 0 ≤ h) :
    ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * (q * h) +
      ((q - n : ℕ) : ℝ) * Real.log ((n : ℝ) * n.factorial) +
      ((q - n : ℕ) : ℝ) * ((q : ℝ) ^ n * (Real.log n.factorial + n * (q * h))) ≤
    (degree_bound_coeff n q : ℝ) * (1 + h) := by
  have hm : ((q - n : ℕ) : ℝ) = q - n := Nat.cast_sub hnq
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ q := by exact_mod_cast hn.trans hnq
  have decomp_component : (n : ℝ) ≤ q := by exact_mod_cast hnq
  have h_q_plus_one_bound : (1 : ℝ) ≤ (q : ℝ) ^ n := one_le_pow₀ integral_valued_implies_bounded_denominator
  have h_factorization_3 : (1 : ℝ) ≤ n.factorial := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hF : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * n.factorial := by
    rw [Nat.factorial_succ]; push_cast; ring
  set F : ℝ := ((n + 1).factorial : ℝ) with h_theta_zero_linear
  set Q : ℝ := (q : ℝ) ^ n with q_zero_eq
  have hC : (degree_bound_coeff n q : ℝ) = 2 * F * (Q * (q : ℝ) ^ 2) := by
    simp only [degree_bound_coeff, h_theta_zero_linear, q_zero_eq]
    push_cast
    ring
  have log_lead_exists : (n : ℝ) + 1 ≤ F := by rw [hF]; nlinarith
  have finite_place_eq : (n : ℝ) ≤ F := by linarith
  have in_tsch_eval : (n.factorial : ℝ) ≤ F := by rw [hF]; nlinarith
  have h_bound_21 : (n : ℝ) * n.factorial ≤ F := by rw [hF]; nlinarith
  have hF0 : 0 ≤ F := by linarith
  have l_ne_one : Real.log ((n : ℝ) * n.factorial) ≤ F := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (n : ℝ) * n.factorial)
    linarith
  have h_l_ne_one : 0 ≤ Real.log ((n : ℝ) * n.factorial) := Real.log_nonneg
      (one_le_mul_of_one_le_of_one_le hn1 h_factorization_3)
  have linear_le_tower : Real.log n.factorial ≤ F := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < n.factorial)
    linarith
  have h_log_two : 0 ≤ Real.log n.factorial := Real.log_nonneg h_factorization_3
  have hm0 : 0 ≤ ((q - n : ℕ) : ℝ) := Nat.cast_nonneg _
  have integrality_iff_real_cast : ((q - n : ℕ) : ℝ) ≤ q := by rw [hm]; linarith
  have h_eq_q : (q : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
  have h_choose_q : 0 ≤ (q : ℝ) * h := mul_nonneg (by linarith) hh
  have hQq : (q : ℝ) ≤ Q * (q : ℝ) ^ 2 := by nlinarith
  have analytic_approx : ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * (q * h) ≤ F * (Q * (q : ℝ) ^
      2) * h := by
    have ha : (n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1) ≤ q * ((n : ℝ) + 1) := by
        rw [hm]; nlinarith
    have h_n_plus_one_le : (n : ℝ) + 1 ≤ F * Q := by nlinarith
    calc _ ≤ (q * ((n : ℝ) + 1)) * (q * h) := mul_le_mul_of_nonneg_right ha h_choose_q
      _ = ((n : ℝ) + 1) * ((q : ℝ) ^ 2 * h) := by ring
      _ ≤ (F * Q) * ((q : ℝ) ^ 2 * h) := mul_le_mul_of_nonneg_right h_n_plus_one_le (mul_nonneg (sq_nonneg _)
          hh)
      _ = F * (Q * (q : ℝ) ^ 2) * h := by ring
  have iterated_tower_bounds_2 : ((q - n : ℕ) : ℝ) * Real.log ((n : ℝ) * n.factorial) ≤ F * (Q * (q : ℝ) ^ 2) := by
    calc _ ≤ (q : ℝ) * F := mul_le_mul integrality_iff_real_cast l_ne_one h_l_ne_one (by linarith)
      _ = F * q := by ring
      _ ≤ F * (Q * (q : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hQq hF0
  have implies_chain_step : ((q - n : ℕ) : ℝ) * ((q : ℝ) ^ n * (Real.log n.factorial + n * (q * h))) ≤
      F * (Q * (q : ℝ) ^ 2) + F * (Q * (q : ℝ) ^ 2) * h := by
    have opaque_X_property_from_group_data : Real.log n.factorial + n * (q * h) ≤ F + F * (q * h) :=
      add_le_add linear_le_tower (mul_le_mul_of_nonneg_right finite_place_eq h_choose_q)
    have h_analytic_closure : 0 ≤ Real.log n.factorial + n * (q * h) := add_nonneg h_log_two (mul_nonneg (by
        linarith) h_choose_q)
    calc _ ≤ (q : ℝ) * (Q * (F + F * (q * h))) :=
          mul_le_mul integrality_iff_real_cast (mul_le_mul_of_nonneg_left opaque_X_property_from_group_data (by linarith)) (mul_nonneg (by linarith)
              h_analytic_closure) (by linarith)
      _ = F * (Q * q) + F * (Q * q ^ 2) * h := by ring
      _ ≤ F * (Q * (q : ℝ) ^ 2) + F * (Q * (q : ℝ) ^ 2) * h := by
          have : Q * q ≤ Q * (q : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h_eq_q (by linarith)
          nlinarith
  rw [hC]
  nlinarith

theorem witt_vector_degree_bound_property : main_inequality_property_height_and_lattice_definitions degree_bound_coeff := by
  classical
  intro K _ _ n q L hn hnq hgen x hx l_x_prime_eq
  have moller_character_formula : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  have h_n_le_q : n ≤ q := le_of_lt hnq
  have l_pos : ∀ j, L j ≠ 0 := fun j h => l_x_prime_eq j (by rw [h, zero_dotProduct])
  have h_nonzero_conductor : ∑ w : InfinitePlace K, (w.mult : ℝ) = (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have det_bound_divisibility : ∀ s : Fin n → Fin q, Function.Injective s → (Matrix.of fun i j => L (s i)
      j).det ≠ 0 := by
    intro s hs
    have h : IsUnit (Matrix.of fun i j => L (s i) j) :=
      Matrix.linearIndependent_rows_iff_isUnit.mp (hgen s hs)
    exact ((Matrix.isUnit_iff_isUnit_det _).mp h).ne_zero
  set E : Finset K := Finset.univ.image x ∪ Finset.univ.image (fun p : Fin q × Fin n => L p.1 p.2) ∪
    Finset.univ.image (fun j => L j ⬝ᵥ x) ∪
    Finset.univ.image (fun (s : Fin n → Fin q) => (Matrix.of fun i j => L (s i) j).det) with hE
  have h_finite_union : (⋃ z ∈ ((E.filter (· ≠ 0) : Finset K) : Set K),
      Function.mulSupport fun v : FinitePlace K => v z).Finite :=
    Set.Finite.biUnion (Finset.finite_toSet _) fun z hz =>
      FinitePlace.hasFiniteMulSupport (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).2
  set U : Finset (FinitePlace K) := h_finite_union.toFinset with hU
  have h_bound_37 : ∀ z ∈ E, z ≠ 0 → ∀ v, v ∉ U → v z = 1 := by
    intro z hz norm_nonneg_z v boolean_component_weight
    by_contra h
    exact boolean_component_weight (h_finite_union.mem_toFinset.mpr
      (Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hz, norm_nonneg_z⟩)) h))
  have hUx : ∀ i, x i ≠ 0 → ∀ v, v ∉ U → v (x i) = 1 := fun i =>
    h_bound_37 _ (by
               rw [hE]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem x (Finset.mem_univ i)))))
  have h_intro_22 : ∀ j i, L j i ≠ 0 → ∀ v, v ∉ U → v (L j i) = 1 := fun j i =>
    h_bound_37 _ (by
               rw [hE]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun p : Fin q × Fin n => L p.1 p.2) (Finset.mem_univ (j, i))))))
  have dot_product_unit : ∀ j, ∀ v, v ∉ U → v (L j ⬝ᵥ x) = 1 := fun j =>
    h_bound_37 _ (by rw [hE]; exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun j => L j ⬝ᵥ x) (Finset.mem_univ j)))) (l_x_prime_eq j)
  have pairwise_disjoint_x : ∀ s : Fin n → Fin q, (Matrix.of fun i j => L (s i) j).det ≠ 0 → ∀ v, v ∉ U →
      v (Matrix.of fun i j => L (s i) j).det = 1 := fun s =>
    h_bound_37 _ (by
      rw [hE]
      exact Finset.mem_union_right _
        (Finset.mem_image_of_mem (fun (s : Fin n → Fin q) => (Matrix.of fun i j => L (s i) j).det)
          (Finset.mem_univ s)))
  have sup_norm_height_pos : ∀ {m : ℕ} (y : Fin m → K), y ≠ 0 → ∀ w : InfinitePlace K, 0 < infinite_place_sup_norm_height_and_lattice_definitions w y := by
    intro m y hy w
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    exact (InfinitePlace.pos_iff.mpr hi).trans_le (le_ciSup (Finite.bddAbove_range (fun i => w (y
        i))) i)
  have h_sup_norm_pos : ∀ {m : ℕ} (y : Fin m → K), y ≠ 0 → ∀ v : FinitePlace K, 0 < finite_place_sup_norm v y := by
    intro m y hy v
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    exact (FinitePlace.pos_iff.mpr hi).trans_le (le_ciSup (Finite.bddAbove_range (fun i => v (y
        i))) i)
  have hxU : ∀ v, v ∉ U → finite_place_sup_norm v x = 1 := fun v boolean_component_weight =>
    unit_valued_finite_place hx v fun i h => hUx i h v boolean_component_weight
  have hLU : ∀ v, v ∉ U → ∀ j, finite_place_sup_norm v (L j) = 1 := fun v boolean_component_weight j =>
    unit_valued_finite_place (l_pos j) v fun i h => h_intro_22 j i h v boolean_component_weight
  have corollary_Q : ∀ v : FinitePlace K,
      0 ≤ (n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := fun v =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr
          v.maximalIdeal.ne_bot)))
  have v_not_in_u : ∀ v, v ∉ U →
      ∑ j : Fin q, Real.log (finite_place_sup_norm v x * finite_place_sup_norm v (L j) / v (L j ⬝ᵥ x)) = 0 := by
    intro v boolean_component_weight
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hxU v boolean_component_weight, hLU v boolean_component_weight j, dot_product_unit j v boolean_component_weight]
    norm_num
  set T : Finset (FinitePlace K) := U.filter fun v =>
    (n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) <
      ∑ j : Fin q, Real.log (finite_place_sup_norm v x * finite_place_sup_norm v (L j) / v (L j ⬝ᵥ x)) with hT
  have norm_eq_self : normalized_place_sum_bound L x * (Module.finrank ℚ K : ℝ) =
      ∑ v ∈ U, min ((n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
        (∑ j : Fin q, Real.log (finite_place_sup_norm v x * finite_place_sup_norm v (L j) / v (L j ⬝ᵥ x))) := by
    unfold normalized_place_sum_bound
    rw [div_mul_cancel₀ _ moller_character_formula.ne']
    refine finsum_eq_sum_of_support_subset _ fun v boolean_component_weight => ?_
    by_contra h
    apply boolean_component_weight
    show min _ _ = 0
    rw [v_not_in_u v fun h' => h (Finset.mem_coe.mpr h'), min_eq_right (corollary_Q v)]
  have h_log_abs_norm : Real.log (product_abs_norms_finite_places T) = ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal :
      ℝ) := by
    unfold product_abs_norms_finite_places
    exact Real.log_prod fun v _ => Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr
        v.maximalIdeal.ne_bot)
  have h_negation : ∑ v ∈ U, ∑ j : Fin q, Real.log (finite_place_sup_norm v x * finite_place_sup_norm v (L j) / v (L j ⬝ᵥ x)) =
      ∑ v ∈ T, ∑ j : Fin q, Real.log (finite_place_sup_norm v x * finite_place_sup_norm v (L j) / v (L j ⬝ᵥ x)) +
        (normalized_place_sum_bound L x * (Module.finrank ℚ K : ℝ) - (n.choose 2 : ℝ) * Real.log (product_abs_norms_finite_places T)) := by
    rw [norm_eq_self, h_log_abs_norm, Finset.mul_sum]
    have h1 := Finset.sum_filter_add_sum_filter_not U (fun v =>
      (n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) <
        ∑ j : Fin q, Real.log (finite_place_sup_norm v x * finite_place_sup_norm v (L j) / v (L j ⬝ᵥ x)))
      (fun v => ∑ j : Fin q, Real.log (finite_place_sup_norm v x * finite_place_sup_norm v (L j) / v (L j ⬝ᵥ x)))
    have h2 := Finset.sum_filter_add_sum_filter_not U (fun v =>
      (n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) <
        ∑ j : Fin q, Real.log (finite_place_sup_norm v x * finite_place_sup_norm v (L j) / v (L j ⬝ᵥ x)))
      (fun v => min ((n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
        (∑ j : Fin q, Real.log (finite_place_sup_norm v x * finite_place_sup_norm v (L j) / v (L j ⬝ᵥ x))))
    rw [← hT] at h1 h2
    have h3 : ∑ v ∈ T, min ((n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
        (∑ j : Fin q, Real.log (finite_place_sup_norm v x * finite_place_sup_norm v (L j) / v (L j ⬝ᵥ x))) =
        ∑ v ∈ T, (n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
      Finset.sum_congr rfl fun v boolean_component_weight => by
        rw [hT] at boolean_component_weight
        exact min_eq_left (le_of_lt (Finset.mem_filter.mp boolean_component_weight).2)
    have h4 : ∑ v ∈ U.filter (fun v => ¬ ((n.choose 2 : ℝ) * Real.log (Ideal.absNorm
        v.maximalIdeal.asIdeal : ℝ) <
        ∑ j : Fin q, Real.log (finite_place_sup_norm v x * finite_place_sup_norm v (L j) / v (L j ⬝ᵥ x)))),
        min ((n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
          (∑ j : Fin q, Real.log (finite_place_sup_norm v x * finite_place_sup_norm v (L j) / v (L j ⬝ᵥ x))) =
        ∑ v ∈ U.filter (fun v => ¬ ((n.choose 2 : ℝ) * Real.log (Ideal.absNorm
            v.maximalIdeal.asIdeal : ℝ) <
        ∑ j : Fin q, Real.log (finite_place_sup_norm v x * finite_place_sup_norm v (L j) / v (L j ⬝ᵥ x)))),
          ∑ j : Fin q, Real.log (finite_place_sup_norm v x * finite_place_sup_norm v (L j) / v (L j ⬝ᵥ x)) :=
      Finset.sum_congr rfl fun v boolean_component_weight => min_eq_right (not_lt.mp (Finset.mem_filter.mp boolean_component_weight).2)
    linarith
  have h_bounded_dependence : ∀ w : InfinitePlace K, ∃ fr : Fin n → Fin q, Function.Injective fr ∧
      ∀ j, j ∉ Set.range fr → ∀ i, w (L (fr i) ⬝ᵥ x) ≤ w (L j ⬝ᵥ x) := fun w =>
    injective_selection_maximal_values h_n_le_q (fun j => w (L j ⬝ᵥ x))
  have finite_place_injective_2 : ∀ v : FinitePlace K, ∃ fr : Fin n → Fin q, Function.Injective fr ∧
      ∀ j, j ∉ Set.range fr → ∀ i, v (L (fr i) ⬝ᵥ x) ≤ v (L j ⬝ᵥ x) := fun v =>
    injective_selection_maximal_values h_n_le_q (fun j => v (L j ⬝ᵥ x))
  choose h_infinite_place chosen_witness h_chosen using h_bounded_dependence
  choose main_upper_bound_expression upper_bound_expr h_upper_bound_3 using finite_place_injective_2
  refine ⟨T, h_infinite_place, main_upper_bound_expression, ⟨fun w => hgen _ (chosen_witness w), fun v _ => hgen _ (upper_bound_expr v)⟩, ?_⟩
  have h_infinite_place_prop : ∀ w : InfinitePlace K,
      ∑ j, Real.log (infinite_place_sup_norm_height_and_lattice_definitions w x * infinite_place_sup_norm_height_and_lattice_definitions w (L j) / w (L j ⬝ᵥ x)) ≤
        ∑ i, Real.log (infinite_place_sup_norm_height_and_lattice_definitions w x / w (L (h_infinite_place w i) ⬝ᵥ x)) +
          ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, infinite_place_sup_norm_height_and_lattice_definitions w (L j))) +
          ((q - n : ℕ) : ℝ) * (Real.log ((n : ℝ) * n.factorial) -
            Real.log (w (Matrix.of fun i j => L (h_infinite_place w i) j).det)) := fun w =>
    abs_value_log_sum_inequality w.1 (fun m => (m : ℝ)) (fun m => Nat.cast_nonneg m)
      (fun t f B hB h => infinite_place_sum_bound_height_and_lattice_definitions w t f B hB h) hn L x hx l_x_prime_eq (h_infinite_place w) (chosen_witness w) (h_chosen w)
      (InfinitePlace.pos_iff.mpr (det_bound_divisibility _ (chosen_witness w)))
      (mul_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr (Nat.factorial_pos n)))
  have forall_place_condition : ∀ v : FinitePlace K,
      ∑ j, Real.log (finite_place_sup_norm v x * finite_place_sup_norm v (L j) / v (L j ⬝ᵥ x)) ≤
        ∑ i, Real.log (finite_place_sup_norm v x / v (L (main_upper_bound_expression v i) ⬝ᵥ x)) +
          ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, finite_place_sup_norm v (L j))) +
          ((q - n : ℕ) : ℝ) * (Real.log ((1 : ℝ) * 1) -
            Real.log (v (Matrix.of fun i j => L (main_upper_bound_expression v i) j).det)) := fun v =>
    abs_value_log_sum_inequality v.1 (fun _ => (1 : ℝ)) (fun _ => zero_le_one)
      (fun t f B hB h => finite_place_sum_bound_height_and_lattice_definitions_3 v t f B hB h) hn L x hx l_x_prime_eq (main_upper_bound_expression v) (upper_bound_expr v) (h_upper_bound_3 v)
      (FinitePlace.pos_iff.mpr (det_bound_divisibility _ (upper_bound_expr v))) (mul_pos one_pos one_pos)
  have h_aeval_sum_zero : Real.log (height_product_height_and_lattice_definitions x) = ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infinite_place_sup_norm_height_and_lattice_definitions w x) +
      ∑ v ∈ U, Real.log (finite_place_sup_norm v x) := log_height_decomposition_polynomial_system_degree_bounds x U (sup_norm_height_pos x hx) (h_sup_norm_pos x hx) hxU
  have hG : ∀ j, Real.log (height_product_height_and_lattice_definitions x) ≤
      ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infinite_place_sup_norm_height_and_lattice_definitions w x * infinite_place_sup_norm_height_and_lattice_definitions w (L j) / w (L j ⬝ᵥ x)) +
        ∑ v ∈ U, Real.log (finite_place_sup_norm v x * finite_place_sup_norm v (L j) / v (L j ⬝ᵥ x)) := by
    intro j
    have hpf := product_formula_log_height_and_lattice_definitions (l_x_prime_eq j) U (dot_product_unit j)
    have hnn := sum_place_logs_nonneg (l_pos j) U (fun i h v boolean_component_weight => h_intro_22 j i h v boolean_component_weight)
    have equiv_via_e6 : ∀ w : InfinitePlace K, Real.log (infinite_place_sup_norm_height_and_lattice_definitions w x * infinite_place_sup_norm_height_and_lattice_definitions w (L j) / w (L j ⬝ᵥ x)) =
        Real.log (infinite_place_sup_norm_height_and_lattice_definitions w x) + Real.log (infinite_place_sup_norm_height_and_lattice_definitions w (L j)) - Real.log (w (L j ⬝ᵥ x)) := fun w => by
      rw [Real.log_div (mul_pos (sup_norm_height_pos x hx w) (sup_norm_height_pos (L j) (l_pos j) w)).ne'
        (InfinitePlace.pos_iff.mpr (l_x_prime_eq j)).ne', Real.log_mul (sup_norm_height_pos x hx w).ne' (sup_norm_height_pos (L j) (l_pos
            j) w).ne']
    have lift_upper_half_plane : ∀ v : FinitePlace K, Real.log (finite_place_sup_norm v x * finite_place_sup_norm v (L j) / v (L j ⬝ᵥ x)) =
        Real.log (finite_place_sup_norm v x) + Real.log (finite_place_sup_norm v (L j)) - Real.log (v (L j ⬝ᵥ x)) := fun v => by
      rw [Real.log_div (mul_pos (h_sup_norm_pos x hx v) (h_sup_norm_pos (L j) (l_pos j) v)).ne'
        (FinitePlace.pos_iff.mpr (l_x_prime_eq j)).ne', Real.log_mul (h_sup_norm_pos x hx v).ne' (h_sup_norm_pos (L j) (l_pos
            j) v).ne']
    rw [h_aeval_sum_zero]
    simp only [equiv_via_e6, lift_upper_half_plane, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    linarith
  have hA : (q : ℝ) * Real.log (height_product_height_and_lattice_definitions x) ≤
      ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ j, Real.log (infinite_place_sup_norm_height_and_lattice_definitions w x * infinite_place_sup_norm_height_and_lattice_definitions w (L j) / w (L j ⬝ᵥ x)) +
        ∑ v ∈ U, ∑ j : Fin q, Real.log (finite_place_sup_norm v x * finite_place_sup_norm v (L j) / v (L j ⬝ᵥ x)) := by
    calc (q : ℝ) * Real.log (height_product_height_and_lattice_definitions x) = ∑ _j : Fin q, Real.log (height_product_height_and_lattice_definitions x) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ j : Fin q, (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infinite_place_sup_norm_height_and_lattice_definitions w x * infinite_place_sup_norm_height_and_lattice_definitions w (L j) /
          w (L j ⬝ᵥ x)) +
          ∑ v ∈ U, Real.log (finite_place_sup_norm v x * finite_place_sup_norm v (L j) / v (L j ⬝ᵥ x))) := Finset.sum_le_sum fun j _
              => hG j
      _ = _ := by
          rw [Finset.sum_add_distrib]
          simp only [Finset.mul_sum]
          congr 1 <;> exact Finset.sum_comm
  have hI2 : ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ j, Real.log (infinite_place_sup_norm_height_and_lattice_definitions w x * infinite_place_sup_norm_height_and_lattice_definitions w (L j) / w (L j
      ⬝ᵥ x)) ≤
      ∑ w : InfinitePlace K, ∑ i, (w.mult : ℝ) * Real.log (infinite_place_sup_norm_height_and_lattice_definitions w x / w (L (h_infinite_place w i) ⬝ᵥ x)) +
        ∑ w : InfinitePlace K, (w.mult : ℝ) *
          (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, infinite_place_sup_norm_height_and_lattice_definitions w (L j))) +
            ((q - n : ℕ) : ℝ) * (Real.log ((n : ℝ) * n.factorial) -
              Real.log (w (Matrix.of fun i j => L (h_infinite_place w i) j).det))) := by
    calc _ ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) * (∑ i, Real.log (infinite_place_sup_norm_height_and_lattice_definitions w x / w (L (h_infinite_place w i) ⬝ᵥ x)) +
          (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, infinite_place_sup_norm_height_and_lattice_definitions w (L j))) +
            ((q - n : ℕ) : ℝ) * (Real.log ((n : ℝ) * n.factorial) -
              Real.log (w (Matrix.of fun i j => L (h_infinite_place w i) j).det)))) :=
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (by linarith [h_infinite_place_prop w])
              (Nat.cast_nonneg _)
      _ = _ := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [mul_add, Finset.mul_sum]
  have zmod_two_2 : ∑ v ∈ T, ∑ j : Fin q, Real.log (finite_place_sup_norm v x * finite_place_sup_norm v (L j) / v (L j ⬝ᵥ x)) ≤
      ∑ v ∈ T, ∑ i, Real.log (finite_place_sup_norm v x / v (L (main_upper_bound_expression v i) ⬝ᵥ x)) +
        ∑ v ∈ T, (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, finite_place_sup_norm v (L
            j))) +
          ((q - n : ℕ) : ℝ) * (Real.log ((1 : ℝ) * 1) - Real.log (v (Matrix.of fun i j => L (main_upper_bound_expression v
              i) j).det))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v _ => by linarith [forall_place_condition v]
  have ha0 : 0 ≤ (n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1) := by positivity
  have q_minus_n_nonneg : 0 ≤ ((q - n : ℕ) : ℝ) := Nat.cast_nonneg _
  have h_mem_ideal_2 : ∀ w : InfinitePlace K, -Real.log (w (Matrix.of fun i j => L (h_infinite_place w i) j).det) ≤
      ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹ := by
    intro w
    have h0 := Real.posLog_sub_posLog_inv (x := w (Matrix.of fun i j => L (h_infinite_place w i) j).det)
    have h1 := Real.posLog_nonneg (x := w (Matrix.of fun i j => L (h_infinite_place w i) j).det)
    have h2 : Real.posLog (w (Matrix.of fun i j => L (h_infinite_place w i) j).det)⁻¹ ≤
        ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹ :=
      Finset.single_le_sum (f := fun (s : Fin n → Fin q) => Real.posLog (w (Matrix.of fun i j => L
          (s i) j).det)⁻¹)
        (fun s _ => Real.posLog_nonneg) (Finset.mem_univ (h_infinite_place w))
    linarith
  have hDF : ∀ v : FinitePlace K, -Real.log (v (Matrix.of fun i j => L (main_upper_bound_expression v i) j).det) ≤
      ∑ s : Fin n → Fin q, Real.posLog (v (Matrix.of fun i j => L (s i) j).det)⁻¹ := by
    intro v
    have h0 := Real.posLog_sub_posLog_inv (x := v (Matrix.of fun i j => L (main_upper_bound_expression v i) j).det)
    have h1 := Real.posLog_nonneg (x := v (Matrix.of fun i j => L (main_upper_bound_expression v i) j).det)
    have h2 : Real.posLog (v (Matrix.of fun i j => L (main_upper_bound_expression v i) j).det)⁻¹ ≤
        ∑ s : Fin n → Fin q, Real.posLog (v (Matrix.of fun i j => L (s i) j).det)⁻¹ :=
      Finset.single_le_sum (f := fun (s : Fin n → Fin q) => Real.posLog (v (Matrix.of fun i j => L
          (s i) j).det)⁻¹)
        (fun s _ => Real.posLog_nonneg) (Finset.mem_univ (main_upper_bound_expression v))
    linarith
  have h_sum_bound_6 : ∑ w : InfinitePlace K, (w.mult : ℝ) *
        (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, infinite_place_sup_norm_height_and_lattice_definitions w (L j))) +
          ((q - n : ℕ) : ℝ) * (Real.log ((n : ℝ) * n.factorial) -
            Real.log (w (Matrix.of fun i j => L (h_infinite_place w i) j).det))) ≤
      ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) *
          ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (max 1 (⨆ j, infinite_place_sup_norm_height_and_lattice_definitions w (L j))) +
        ((q - n : ℕ) : ℝ) * ((Module.finrank ℚ K : ℝ) * Real.log ((n : ℝ) * n.factorial)) +
        ((q - n : ℕ) : ℝ) * ∑ w : InfinitePlace K, (w.mult : ℝ) *
          ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹ := by
    calc _ ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) *
          (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, infinite_place_sup_norm_height_and_lattice_definitions w (L j))) +
            ((q - n : ℕ) : ℝ) * (Real.log ((n : ℝ) * n.factorial) +
              ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹)) :=
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
            (by linarith [mul_le_mul_of_nonneg_left (h_mem_ideal_2 w) q_minus_n_nonneg]) (Nat.cast_nonneg _)
      _ = _ := by
          have e : ∀ w : InfinitePlace K, (w.mult : ℝ) *
              (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, infinite_place_sup_norm_height_and_lattice_definitions w (L
                  j))) +
                ((q - n : ℕ) : ℝ) * (Real.log ((n : ℝ) * n.factorial) +
                  ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹)) =
              ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * ((w.mult : ℝ) * Real.log (max 1 (⨆
                  j, infinite_place_sup_norm_height_and_lattice_definitions w (L j)))) +
                ((q - n : ℕ) : ℝ) * Real.log ((n : ℝ) * n.factorial) * (w.mult : ℝ) +
                ((q - n : ℕ) : ℝ) * ((w.mult : ℝ) *
                  ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i)
                      j).det)⁻¹) := fun w => by ring
          rw [Finset.sum_congr rfl fun w _ => e w, Finset.sum_add_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, h_nonzero_conductor]
          ring
  have sum_log_bound : ∑ v ∈ T, (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j,
      finite_place_sup_norm v (L j))) +
          ((q - n : ℕ) : ℝ) * (Real.log ((1 : ℝ) * 1) - Real.log (v (Matrix.of fun i j => L (main_upper_bound_expression v
              i) j).det))) ≤
      ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * ∑ v ∈ U, Real.log (max 1 (⨆ j, finite_place_sup_norm v (L
          j))) +
        ((q - n : ℕ) : ℝ) * ∑ v ∈ U, ∑ s : Fin n → Fin q, Real.posLog (v (Matrix.of fun i j => L
            (s i) j).det)⁻¹ := by
    have h_log_one : Real.log ((1 : ℝ) * 1) = 0 := by norm_num
    calc _ ≤ ∑ v ∈ T, (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, finite_place_sup_norm
           v (L j))) +
          ((q - n : ℕ) : ℝ) * ∑ s : Fin n → Fin q, Real.posLog (v (Matrix.of fun i j => L (s i)
              j).det)⁻¹) :=
          Finset.sum_le_sum fun v _ => by
            rw [h_log_one]; linarith [mul_le_mul_of_nonneg_left (hDF v) q_minus_n_nonneg]
      _ ≤ ∑ v ∈ U, (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, finite_place_sup_norm v
          (L j))) +
          ((q - n : ℕ) : ℝ) * ∑ s : Fin n → Fin q, Real.posLog (v (Matrix.of fun i j => L (s i)
              j).det)⁻¹) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (by
              rw [hT]; exact Finset.filter_subset _ _) fun v _ _ => ?_
          exact add_nonneg (mul_nonneg ha0 (Real.log_nonneg (le_max_left _ _)))
            (mul_nonneg q_minus_n_nonneg (Finset.sum_nonneg fun s _ => Real.posLog_nonneg))
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hSM := height_bound_for_matrix_rows hn L U h_intro_22
  have hP : ∑ w : InfinitePlace K, (w.mult : ℝ) *
        ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹ +
      ∑ v ∈ U, ∑ s : Fin n → Fin q, Real.posLog (v (Matrix.of fun i j => L (s i) j).det)⁻¹ ≤
      (q : ℝ) ^ n * ((Module.finrank ℚ K : ℝ) * Real.log n.factorial +
        n * (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (max 1 (⨆ j, infinite_place_sup_norm_height_and_lattice_definitions w (L j))) +
          ∑ v ∈ U, Real.log (max 1 (⨆ j, finite_place_sup_norm v (L j))))) := by
    have theta_series_eq : ∑ w : InfinitePlace K, (w.mult : ℝ) *
          ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹ +
        ∑ v ∈ U, ∑ s : Fin n → Fin q, Real.posLog (v (Matrix.of fun i j => L (s i) j).det)⁻¹ =
        ∑ s : Fin n → Fin q, (∑ w : InfinitePlace K, (w.mult : ℝ) *
          Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹ +
          ∑ v ∈ U, Real.posLog (v (Matrix.of fun i j => L (s i) j).det)⁻¹) := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.mul_sum]
      congr 1 <;> exact Finset.sum_comm
    rw [theta_series_eq]
    calc _ ≤ ∑ _s : Fin n → Fin q, ((Module.finrank ℚ K : ℝ) * Real.log n.factorial +
          n * (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (max 1 (⨆ j, infinite_place_sup_norm_height_and_lattice_definitions w (L j))) +
            ∑ v ∈ U, Real.log (max 1 (⨆ j, finite_place_sup_norm v (L j))))) :=
          Finset.sum_le_sum fun s _ => determinant_height_bound_polynomial_system_degree_bounds L s U (pairwise_disjoint_x s)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_pow]
  obtain ⟨h_main_result_5, hD0, -, -⟩ := main_theorem_instance K n q L ∅
  have h_sum_bound_2 := factorial_log_inequality hn h_n_le_q h_main_result_5
  have h_shifted_eval : 1 + sup_height_over_rows L ≤ height_bound_with_discriminant_height_and_lattice_definitions L := by unfold height_bound_with_discriminant_height_and_lattice_definitions; linarith
  have valuation_compat_2 : (0 : ℝ) ≤ degree_bound_coeff n q := Nat.cast_nonneg _
  set finset_inr_univ := ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (max 1 (⨆ j, infinite_place_sup_norm_height_and_lattice_definitions w (L j))) with hSI
  set derivation_frame_existence := ∑ v ∈ U, Real.log (max 1 (⨆ j, finite_place_sup_norm v (L j))) with h_finite_dim_field
  have finset_inr_nonneg : 0 ≤ finset_inr_univ + derivation_frame_existence := by
    rw [hSI, h_finite_dim_field]
    exact add_nonneg (Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg
        (le_max_left _ _)))
      (Finset.sum_nonneg fun v _ => Real.log_nonneg (le_max_left _ _))
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have h_log_height_nonneg_2 : (0 : ℝ) ≤ (q : ℝ) ^ n := by positivity
  have h1 : ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * (finset_inr_univ + derivation_frame_existence) ≤
      ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * (q * ((Module.finrank ℚ K : ℝ) * sup_height_over_rows L)) :=
    mul_le_mul_of_nonneg_left hSM ha0
  have h3 : ((q - n : ℕ) : ℝ) * ((q : ℝ) ^ n * ((Module.finrank ℚ K : ℝ) * Real.log n.factorial +
      n * (finset_inr_univ + derivation_frame_existence))) ≤
      ((q - n : ℕ) : ℝ) * ((q : ℝ) ^ n * ((Module.finrank ℚ K : ℝ) * Real.log n.factorial +
        n * (q * ((Module.finrank ℚ K : ℝ) * sup_height_over_rows L)))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add (le_refl _)
        (mul_le_mul_of_nonneg_left hSM quadratic_form_real_part_nonnegativity)) h_log_height_nonneg_2) q_minus_n_nonneg
  have h2 := mul_le_mul_of_nonneg_left hP q_minus_n_nonneg
  have h4 := mul_le_mul_of_nonneg_left (h_sum_bound_2.trans (mul_le_mul_of_nonneg_left h_shifted_eval valuation_compat_2)) moller_character_formula.le
  have v_le_bound_expr : (q : ℝ) * Real.log (height_product_height_and_lattice_definitions x) ≤
      ((∑ w : InfinitePlace K, ∑ i, (w.mult : ℝ) * Real.log (infinite_place_sup_norm_height_and_lattice_definitions w x / w (L (h_infinite_place w i) ⬝ᵥ x))) +
        ∑ v ∈ T, ∑ i, Real.log (finite_place_sup_norm v x / v (L (main_upper_bound_expression v i) ⬝ᵥ x))) +
      normalized_place_sum_bound L x * (Module.finrank ℚ K : ℝ) - (n.choose 2 : ℝ) * Real.log (product_abs_norms_finite_places T) +
      (degree_bound_coeff n q : ℝ) * height_bound_with_discriminant_height_and_lattice_definitions L * (Module.finrank ℚ K : ℝ) := by
    linarith [hA, h_negation, hI2, zmod_two_2, h_sum_bound_6, sum_log_bound, h1, h2, h3, h4]
  have iterated_deriv_eq : (Module.finrank ℚ K : ℝ) * (Module.finrank ℚ K : ℝ)⁻¹ = 1 := mul_inv_cancel₀ moller_character_formula.ne'
  show (q : ℝ) * (Real.log (height_product_height_and_lattice_definitions x) / (Module.finrank ℚ K : ℝ)) ≤
    ((∑ w : InfinitePlace K, ∑ i, (w.mult : ℝ) * Real.log (infinite_place_sup_norm_height_and_lattice_definitions w x / w (L (h_infinite_place w i) ⬝ᵥ x))) +
        ∑ v ∈ T, ∑ i, Real.log (finite_place_sup_norm v x / v (L (main_upper_bound_expression v i) ⬝ᵥ x))) / (Module.finrank ℚ K : ℝ) +
      normalized_place_sum_bound L x - (n.choose 2 : ℝ) * (Real.log (product_abs_norms_finite_places T) / (Module.finrank ℚ K : ℝ)) +
      (degree_bound_coeff n q : ℝ) * height_bound_with_discriminant_height_and_lattice_definitions L
  calc (q : ℝ) * (Real.log (height_product_height_and_lattice_definitions x) / (Module.finrank ℚ K : ℝ)) =
        (q : ℝ) * Real.log (height_product_height_and_lattice_definitions x) * (Module.finrank ℚ K : ℝ)⁻¹ := by ring
    _ ≤ (((∑ w : InfinitePlace K, ∑ i, (w.mult : ℝ) * Real.log (infinite_place_sup_norm_height_and_lattice_definitions w x / w (L (h_infinite_place w i) ⬝ᵥ x))) +
        ∑ v ∈ T, ∑ i, Real.log (finite_place_sup_norm v x / v (L (main_upper_bound_expression v i) ⬝ᵥ x))) +
      normalized_place_sum_bound L x * (Module.finrank ℚ K : ℝ) - (n.choose 2 : ℝ) * Real.log (product_abs_norms_finite_places T) +
      (degree_bound_coeff n q : ℝ) * height_bound_with_discriminant_height_and_lattice_definitions L * (Module.finrank ℚ K : ℝ)) * (Module.finrank ℚ K : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right v_le_bound_expr (inv_nonneg.mpr moller_character_formula.le)
    _ = _ := by
        rw [show ∀ a b c e : ℝ, (a + b * (Module.finrank ℚ K : ℝ) - c + e * (Module.finrank ℚ K :
            ℝ)) *
            (Module.finrank ℚ K : ℝ)⁻¹ = a * (Module.finrank ℚ K : ℝ)⁻¹ +
              b * ((Module.finrank ℚ K : ℝ) * (Module.finrank ℚ K : ℝ)⁻¹) - c * (Module.finrank ℚ
                  K : ℝ)⁻¹ +
              e * ((Module.finrank ℚ K : ℝ) * (Module.finrank ℚ K : ℝ)⁻¹) from fun a b c e => by
                  ring, iterated_deriv_eq]
        ring

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
