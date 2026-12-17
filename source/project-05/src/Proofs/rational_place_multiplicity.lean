module
public import Proofs.uniform_height_bound_lattice

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField

theorem infinite_place_of_rat_is_abs (w : InfinitePlace ℚ) (k : ℤ) : w (k : ℚ) = |(k : ℝ)| := by
  rw [← InfinitePlace.norm_embedding_eq, map_intCast, Complex.norm_intCast]

theorem sum_of_infinite_place_multiplicities_eq_one : ∑ v : InfinitePlace ℚ, v.mult = 1 := by
  rw [InfinitePlace.sum_mult_eq, Module.finrank_self]

theorem infinite_place_of_rat_multiplicity_one (w : InfinitePlace ℚ) : w.mult = 1 := by
  have hle : w.mult ≤ ∑ v : InfinitePlace ℚ, v.mult :=
    Finset.single_le_sum (fun v _ => Nat.zero_le v.mult) (Finset.mem_univ w)
  have hpos : 0 < w.mult := w.mult_pos
  rw [sum_of_infinite_place_multiplicities_eq_one] at hle
  omega

theorem card_infinite_places_of_rat_eq_one : Fintype.card (InfinitePlace ℚ) = 1 := by
  have hs := sum_of_infinite_place_multiplicities_eq_one
  simp only [infinite_place_of_rat_multiplicity_one, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_one] at hs
  exact hs

theorem infinite_place_of_rat_nonempty : Nonempty (InfinitePlace ℚ) :=
  Fintype.card_pos_iff.mp (by rw [card_infinite_places_of_rat_eq_one]; exact Nat.one_pos)

theorem finite_place_of_rat_bounded_by_one (v : FinitePlace ℚ) (k : ℤ) : v (k : ℚ) ≤ 1 := by
  have h := FinitePlace.norm_le_one ℚ v.maximalIdeal (k : 𝓞 ℚ)
  rw [← FinitePlace.mk_maximalIdeal v, FinitePlace.mk_apply]
  simpa using h

theorem finite_place_of_rat_sends_one_to_one (v : FinitePlace ℚ) : v (1 : ℚ) = 1 := by
  rw [← FinitePlace.mk_maximalIdeal v, FinitePlace.mk_apply, map_one, norm_one]

theorem finite_place_product_formula_with_unit {n : ℕ} (v : FinitePlace ℚ) (z : Fin n → ℤ) (i₀ : Fin n)
    (h1 : z i₀ = 1) : finite_place_sup_norm v (fun i => (z i : ℚ)) = 1 := by
  have : Nonempty (Fin n) := ⟨i₀⟩
  apply le_antisymm
  · exact ciSup_le fun i => finite_place_of_rat_bounded_by_one v (z i)
  · have h := le_ciSup (Set.finite_range fun i => v (z i : ℚ)).bddAbove i₀
    simp only [h1, Int.cast_one, finite_place_of_rat_sends_one_to_one] at h
    exact h

theorem infinite_place_product_formula_equals_abs {n : ℕ} (w : InfinitePlace ℚ) (z : Fin n → ℤ) :
    infinite_place_sup_norm_height_and_lattice_definitions w (fun i => (z i : ℚ)) = sup_norm_integer_vector z := by
  unfold infinite_place_sup_norm_height_and_lattice_definitions sup_norm_integer_vector
  simp only [infinite_place_of_rat_is_abs]

theorem height_product_eq_sup_norm_when_has_one {n : ℕ} (z : Fin n → ℤ) (i₀ : Fin n) (h1 : z i₀ = 1) :
    height_product_height_and_lattice_definitions (fun i => (z i : ℚ)) = sup_norm_integer_vector z := by
  have hw : ∀ w : InfinitePlace ℚ, infinite_place_sup_norm_height_and_lattice_definitions w (fun i => (z i : ℚ)) ^ w.mult = sup_norm_integer_vector z := fun w => by
    rw [infinite_place_of_rat_multiplicity_one, pow_one, infinite_place_product_formula_equals_abs]
  unfold height_product_height_and_lattice_definitions
  rw [finprod_congr fun v => finite_place_product_formula_with_unit v z i₀ h1, finprod_one, mul_one,
    Finset.prod_congr rfl fun w _ => hw w, Finset.prod_const, Finset.card_univ,
    card_infinite_places_of_rat_eq_one, pow_one]

theorem log_height_eq_log_sup_norm_when_has_one {n : ℕ} (z : Fin n → ℤ) (i₀ : Fin n) (h1 : z i₀ = 1) :
    degree_weight_finsupp (fun i => (z i : ℚ)) = Real.log (sup_norm_integer_vector z) := by
  unfold degree_weight_finsupp
  rw [height_product_eq_sup_norm_when_has_one z i₀ h1, Module.finrank_self, Nat.cast_one, div_one]

theorem sup_norm_equals_max_abs {n : ℕ} (z : Fin n → ℤ) (M : ℝ) (j : Fin n) (hj : |(z j : ℝ)| = M)
    (h : ∀ i, |(z i : ℝ)| ≤ M) : sup_norm_integer_vector z = M := by
  have : Nonempty (Fin n) := ⟨j⟩
  apply le_antisymm (ciSup_le h)
  rw [← hj]
  exact le_ciSup (Set.finite_range fun i => |(z i : ℝ)|).bddAbove j

theorem log_discr_is_zero : Real.log |(discr ℚ : ℝ)| = 0 := by
  rw [NumberField.discr_rat]; simp

theorem exists_nat_log_exceeds_bound (B : ℝ) : ∃ N : ℕ, 1 ≤ N ∧ B < Real.log N := by
  refine ⟨⌈Real.exp B⌉₊ + 1, by omega, ?_⟩
  have h : Real.exp B < ((⌈Real.exp B⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast; linarith [Nat.le_ceil (Real.exp B)]
  have := Real.log_lt_log (Real.exp_pos B) h
  rwa [Real.log_exp] at this

def std_basis_three : Fin 3 → Fin 3 → ℚ := fun r => Pi.single r 1

theorem std_basis_three_dot_extract (r : Fin 3) (x : Fin 3 → ℚ) : std_basis_three r ⬝ᵥ x = x r := by
  simp [std_basis_three, dotProduct, Pi.single_apply]

theorem std_basis_three_linear_independent : LinearIndependent ℚ std_basis_three := by
  convert (Pi.basisFun ℚ (Fin 3)).linearIndependent using 1
  funext r
  simp [std_basis_three]

theorem std_basis_three_satisfies_adelic_condition :
    pair_nonvanishing_indexed_family std_basis_three (∅ : Finset (FinitePlace ℚ)) (fun _ => id) (fun _ => id) :=
  ⟨fun _ => std_basis_three_linear_independent, fun v boolean_component_weight => by simp at boolean_component_weight⟩

theorem std_basis_three_prepended_unity_height_zero (r : Fin 3) : height_with_unity_prepended (std_basis_three r) = 0 := by
  have e : (Fin.cons 1 (std_basis_three r) : Fin (3 + 1) → ℚ) =
      fun i => (((Fin.cons (1 : ℤ) (Pi.single r (1 : ℤ)) : Fin (3 + 1) → ℤ) i : ℤ) : ℚ) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · by_cases h : j = r <;> simp [std_basis_three, h]
  have hb : ∀ i, |(((Fin.cons (1 : ℤ) (Pi.single r (1 : ℤ)) : Fin (3 + 1) → ℤ) i : ℤ) : ℝ)| ≤ 1 := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · by_cases h : j = r <;> simp [h]
  unfold height_with_unity_prepended
  rw [e, log_height_eq_log_sup_norm_when_has_one _ 0 (by simp), sup_norm_equals_max_abs _ 1 0 (by simp) hb, Real.log_one]

theorem std_basis_three_sup_row_height_zero : sup_height_over_rows std_basis_three = 0 := by
  unfold sup_height_over_rows
  simp [std_basis_three_prepended_unity_height_zero]

theorem place_product_bound_std_basis_three_empty_eq_one : place_product_bound std_basis_three (∅ : Finset (FinitePlace ℚ)) = 1 := by
  unfold place_product_bound product_abs_norms_finite_places
  rw [std_basis_three_sup_row_height_zero, log_discr_is_zero, Finset.prod_empty, Real.log_one]
  norm_num

theorem simplified_place_product_bound_std_basis_three_eq_one : simplified_place_product_bound std_basis_three = 1 := by
  unfold simplified_place_product_bound
  rw [std_basis_three_sup_row_height_zero, log_discr_is_zero]
  norm_num

theorem lhs_std_basis_three_last_coord_zero_eq_zero (x : Fin 3 → ℚ) (hx : x 2 = 0) :
    lhs std_basis_three (∅ : Finset (FinitePlace ℚ)) (fun _ => id) (fun _ => id) x = 0 := by
  obtain ⟨w⟩ := infinite_place_of_rat_nonempty
  have h0 : w (0 : ℚ) = 0 := by simp
  unfold lhs
  rw [Finset.prod_empty, mul_one]
  refine Finset.prod_eq_zero (Finset.mem_univ w) (Finset.prod_eq_zero (Finset.mem_univ 2) ?_)
  simp only [id, std_basis_three_dot_extract, hx, infinite_place_of_rat_multiplicity_one, pow_one]
  rw [h0, zero_div]

def vec_one_N_zero (N : ℕ) : Fin 3 → ℤ := ![1, N, 0]

def vec_zero_zero_one : Fin 3 → ℤ := ![0, 0, 1]

def arithmetic_triple (N : ℕ) : Fin 3 → ℤ := ![1, N, -((N : ℤ) + 1)]

theorem sup_norm_triple_one_N_zero_eq_N (N : ℕ) (hN : 1 ≤ N) : sup_norm_integer_vector (vec_one_N_zero N) = N := by
  refine sup_norm_equals_max_abs _ _ 1 (by simp [vec_one_N_zero]) fun i => ?_
  fin_cases i <;> simp [vec_one_N_zero, hN]

theorem sup_norm_triple_zero_zero_one_eq_one : sup_norm_integer_vector vec_zero_zero_one = 1 := by
  refine sup_norm_equals_max_abs _ _ 2 (by simp [vec_zero_zero_one]) fun i => ?_
  fin_cases i <;> simp [vec_zero_zero_one]

theorem height_of_arithmetic_triple (N : ℕ) : sup_norm_integer_vector (arithmetic_triple N) = (N : ℝ) + 1 := by
  have h0 : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
  have hj : |((arithmetic_triple N 2 : ℤ) : ℝ)| = (N : ℝ) + 1 := by
    show |(((-((N : ℤ) + 1)) : ℤ) : ℝ)| = _
    push_cast
    rw [abs_neg, abs_of_nonneg h0]
  refine sup_norm_equals_max_abs _ _ 2 hj fun i => ?_
  fin_cases i
  · simp [arithmetic_triple]
  · simp [arithmetic_triple]
  · exact hj.le

theorem exists_small_height_orthogonal (t : ℕ) (B : ℝ) :
    ∃ x : Fin 3 → ℚ, x ≠ 0 ∧
      lhs std_basis_three (∅ : Finset (FinitePlace ℚ)) (fun _ => id) (fun _ => id) x ≤
        height_product_height_and_lattice_definitions x ^ (-(((3 : ℕ) : ℝ) + 1 / ((t : ℝ) + 1))) ∧
      B < degree_weight_finsupp x ∧ ∃ y : Fin 3 → ℚ, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ degree_weight_finsupp y = 0 := by
  obtain ⟨N, hN, hB⟩ := exists_nat_log_exceeds_bound B
  refine ⟨fun i => (vec_one_N_zero N i : ℚ), ?_, ?_, ?_, fun i => (vec_zero_zero_one i : ℚ), ?_, ?_, ?_⟩
  · intro h
    have := congrFun h 0
    simp [vec_one_N_zero] at this
  · rw [lhs_std_basis_three_last_coord_zero_eq_zero _ (by simp [vec_one_N_zero]),
      height_product_eq_sup_norm_when_has_one (vec_one_N_zero N) 0 (by simp [vec_one_N_zero]), sup_norm_triple_one_N_zero_eq_N N hN]
    positivity
  · rwa [log_height_eq_log_sup_norm_when_has_one (vec_one_N_zero N) 0 (by simp [vec_one_N_zero]), sup_norm_triple_one_N_zero_eq_N N hN]
  · intro h
    have := congrFun h 2
    simp [vec_zero_zero_one] at this
  · simp [dotProduct, Fin.sum_univ_three, vec_one_N_zero, vec_zero_zero_one]
  · rw [log_height_eq_log_sup_norm_when_has_one vec_zero_zero_one 2 (by simp [vec_zero_zero_one]), sup_norm_triple_zero_zero_one_eq_one, Real.log_one]

theorem exists_vector_with_bounded_orthogonal (t A : ℕ) :
    Module.finrank ℚ ℚ = 1 ∧
      pair_nonvanishing_indexed_family std_basis_three (∅ : Finset (FinitePlace ℚ)) (fun _ => id) (fun _ => id) ∧
      ∃ x : Fin 3 → ℚ, x ≠ 0 ∧
        lhs std_basis_three (∅ : Finset (FinitePlace ℚ)) (fun _ => id) (fun _ => id) x ≤
          height_product_height_and_lattice_definitions x ^ (-(((3 : ℕ) : ℝ) + 1 / ((t : ℝ) + 1))) ∧
        (A : ℝ) * place_product_bound std_basis_three (∅ : Finset (FinitePlace ℚ)) < degree_weight_finsupp x ∧
        ∃ y : Fin 3 → ℚ, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧
          degree_weight_finsupp y ≤ A * place_product_bound std_basis_three (∅ : Finset (FinitePlace ℚ)) := by
  obtain ⟨x, hx, hl, hB, y, hy, hxy, hy0⟩ :=
    exists_small_height_orthogonal t ((A : ℝ) * place_product_bound std_basis_three (∅ : Finset (FinitePlace ℚ)))
  refine ⟨Module.finrank_self ℚ, std_basis_three_satisfies_adelic_condition, x, hx, hl, hB, y, hy, hxy, ?_⟩
  rw [hy0, place_product_bound_std_basis_three_empty_eq_one]
  positivity

theorem exists_integer_vector_with_bounded_log_orthogonal (t A : ℕ) :
    Module.finrank ℚ ℚ = 1 ∧ LinearIndependent ℚ (fun i : Fin 3 => std_basis_three (id i)) ∧
      ∃ x : Fin 3 → ℤ, x ≠ 0 ∧
        ∏ i : Fin 3, ‖∑ j : Fin 3, (Rat.castHom ℂ) (std_basis_three (id i) j) * (x j : ℂ)‖ ≤
          sup_norm_integer_vector x ^ (-(1 / ((t : ℝ) + 1))) ∧
        (A : ℝ) * simplified_place_product_bound std_basis_three < Real.log (sup_norm_integer_vector x) ∧
        ∃ y : Fin 3 → ℤ, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ Real.log (sup_norm_integer_vector y) ≤ A * simplified_place_product_bound std_basis_three := by
  obtain ⟨N, hN, hB⟩ := exists_nat_log_exceeds_bound ((A : ℝ) * simplified_place_product_bound std_basis_three)
  refine ⟨Module.finrank_self ℚ, std_basis_three_linear_independent, vec_one_N_zero N, ?_, ?_, ?_,
    vec_zero_zero_one, ?_, ?_, ?_⟩
  · intro h
    have := congrFun h 0
    simp [vec_one_N_zero] at this
  · rw [Finset.prod_eq_zero (Finset.mem_univ 2)
      (by simp [std_basis_three, Pi.single_apply, vec_one_N_zero]),
      sup_norm_triple_one_N_zero_eq_N N hN]
    positivity
  · rwa [sup_norm_triple_one_N_zero_eq_N N hN]
  · intro h
    have := congrFun h 2
    simp [vec_zero_zero_one] at this
  · simp [dotProduct, Fin.sum_univ_three, vec_one_N_zero, vec_zero_zero_one]
  · rw [sup_norm_triple_zero_zero_one_eq_one, Real.log_one, simplified_place_product_bound_std_basis_three_eq_one]
    positivity

theorem arithmetic_triple_sums_to_zero (N : ℕ) : ∑ i : Fin 3, (arithmetic_triple N i : ℚ) = 0 := by
  simp [Fin.sum_univ_three, arithmetic_triple]
  ring

theorem arithmetic_triple_satisfies (N : ℕ) (hN : 1 ≤ N) :
    no_proper_subsum_zero (n := 2) (fun i : Fin 3 => (arithmetic_triple N i : ℚ)) := by
  have hN' : (1 : ℚ) ≤ N := by exact_mod_cast hN
  intro I kernel_nonzero huniv
  have e : ∑ i ∈ I, (arithmetic_triple N i : ℚ) =
      ∑ i : Fin 3, if i ∈ I then (arithmetic_triple N i : ℚ) else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [e, Fin.sum_univ_three]
  by_cases h0 : (0 : Fin 3) ∈ I <;> by_cases h1 : (1 : Fin 3) ∈ I <;>
    by_cases h2 : (2 : Fin 3) ∈ I
  · exact absurd (Finset.eq_univ_of_forall fun i => by fin_cases i <;> assumption) huniv
  all_goals first
    | (obtain ⟨i, hi⟩ := kernel_nonzero; fin_cases i <;> contradiction)
    | (simp only [h0, h1, h2, ite_true, ite_false]
       simp only [arithmetic_triple, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
         Matrix.cons_val_two, Matrix.tail_cons]
       push_cast
       intro h
       linarith)

theorem exists_zero_sum_vector_large (B : ℝ) :
    ∃ x : Fin 3 → ℚ, ∑ i, x i = 0 ∧ no_proper_subsum_zero (n := 2) x ∧ B < degree_weight_finsupp x := by
  obtain ⟨N, hN, hB⟩ := exists_nat_log_exceeds_bound B
  refine ⟨fun i => (arithmetic_triple N i : ℚ), arithmetic_triple_sums_to_zero N,
    arithmetic_triple_satisfies N hN, ?_⟩
  rw [log_height_eq_log_sup_norm_when_has_one (arithmetic_triple N) 0 (by simp [arithmetic_triple]), height_of_arithmetic_triple N]
  exact hB.trans (Real.log_lt_log (by exact_mod_cast hN) (by linarith))


theorem rational_vector_integer_decomposition_height_and_lattice_definitions {n : ℕ} (y : Fin n → ℚ) (hy : y ≠ 0) :
    ∃ (c : ℚ) (z : Fin n → ℤ), c ≠ 0 ∧ Finset.univ.gcd z = 1 ∧ y = c • fun i => (z i : ℚ) := by
  classical
  have hD : (∏ j, ((y j).den : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => by exact_mod_cast (y j).den_ne_zero
  obtain ⟨w, hw⟩ : ∃ w : Fin n → ℤ, ∀ i, (w i : ℚ) = (∏ j, ((y j).den : ℚ)) * y i := by
    refine ⟨fun i => (y i).num * ∏ j ∈ Finset.univ.erase i, ((y j).den : ℤ), fun i => ?_⟩
    have hp : ((y i).den : ℚ) * ∏ j ∈ Finset.univ.erase i, ((y j).den : ℚ) =
        ∏ j, ((y j).den : ℚ) :=
      Finset.mul_prod_erase _ (fun j => ((y j).den : ℚ)) (Finset.mem_univ i)
    push_cast
    rw [← hp, ← Rat.mul_den_eq_num]
    ring
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy
  have : Nonempty (Fin n) := ⟨i₀⟩
  obtain ⟨z, hz, hgcd⟩ := Finset.extract_gcd w Finset.univ_nonempty
  have hg : ((Finset.univ.gcd w : ℤ) : ℚ) ≠ 0 := by
    intro h0
    have h1 : w i₀ = 0 :=
      Finset.gcd_eq_zero_iff.mp (by exact_mod_cast h0) i₀ (Finset.mem_univ _)
    have h2 := hw i₀
    rw [h1, Int.cast_zero] at h2
    exact mul_ne_zero hD hi₀ h2.symm
  refine ⟨((Finset.univ.gcd w : ℤ) : ℚ) / ∏ j, ((y j).den : ℚ), z, div_ne_zero hg hD, hgcd, ?_⟩
  funext i
  have h1 := hw i
  rw [hz i (Finset.mem_univ i)] at h1
  push_cast at h1
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hD]
  linear_combination -h1

private theorem height_eq_mul_height_height_and_lattice_definitions_4 {K : Type} [Field K] [NumberField K] {n : ℕ} (x : Fin n → K)
    (hx : x ≠ 0) : height_product_height_and_lattice_definitions x = Height.mulHeight x := by
  rw [NumberField.mulHeight_eq hx]
  rfl

theorem of_scaled_primitive_integer {n : ℕ} [Nonempty (Fin n)] (c : ℚ) (z : Fin n → ℤ) (hc : c ≠ 0)
    (hz : Finset.univ.gcd z = 1) :
    degree_weight_finsupp (c • fun i => (z i : ℚ)) = Real.log (((⨆ i, |z i| : ℤ)) : ℝ) := by
  have norm_nonneg_z : (fun i => (z i : ℚ)) ≠ 0 := by
    intro h
    apply one_ne_zero (α := ℤ)
    rw [← hz]
    refine Finset.gcd_eq_zero_iff.mpr fun i _ => ?_
    have := congrFun h i
    simpa using this
  unfold degree_weight_finsupp
  rw [height_eq_mul_height_height_and_lattice_definitions_4 _ (smul_ne_zero hc norm_nonneg_z), Height.mulHeight_smul_eq_mulHeight _ hc,
    Module.finrank_self, Nat.cast_one, div_one,
    show (fun i => (z i : ℚ)) = Int.cast ∘ z from rfl, Rat.mulHeight_eq_max_abs_of_gcd_eq_one hz]

def geometric_triple (N : ℕ) : Fin 3 → ℤ := ![1, N, (N : ℤ) ^ 2]

theorem geometric_triple_linear_independence (N : ℕ) (hN : 1 ≤ N) (a b c : ℤ) (ha : |a| < N)
    (hb : |b| < N) (h : a + b * N + c * (N : ℤ) ^ 2 = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have valuation_bound_submodule_2 : (N : ℤ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have ha0 : a = 0 := Int.eq_zero_of_abs_lt_dvd ⟨-(b + c * N), by linear_combination h⟩ ha
  subst ha0
  have h' : b + c * N = 0 := by
    have h2 : (N : ℤ) * (b + c * N) = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left valuation_bound_submodule_2
  have corollary_Q : b = 0 := Int.eq_zero_of_abs_lt_dvd ⟨-c, by linear_combination h'⟩ hb
  subst corollary_Q
  refine ⟨rfl, rfl, ?_⟩
  have h3 : c * N = 0 := by linear_combination h'
  exact (mul_eq_zero.mp h3).resolve_right valuation_bound_submodule_2

theorem orthogonal_to_geometric_triple_height_bound (N : ℕ) (hN : 1 ≤ N) (y : Fin 3 → ℚ) (hy : y ≠ 0)
    (hyx : y ⬝ᵥ (fun i => (geometric_triple N i : ℚ)) = 0) : Real.log N ≤ degree_weight_finsupp y := by
  obtain ⟨c, z, hc, hz, hyz⟩ := rational_vector_integer_decomposition_height_and_lattice_definitions y hy
  subst hyz
  rw [of_scaled_primitive_integer c z hc hz]
  have hrel : z 0 + z 1 * N + z 2 * (N : ℤ) ^ 2 = 0 := by
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three, geometric_triple,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons] at hyx
    push_cast at hyx
    have h1 : c * (((z 0 + z 1 * N + z 2 * (N : ℤ) ^ 2 : ℤ)) : ℚ) = 0 := by
      push_cast
      linear_combination hyx
    exact_mod_cast (mul_eq_zero.mp h1).resolve_left hc
  have hM : ∀ i, |z i| ≤ ⨆ j, |z j| := fun i =>
    le_ciSup (Set.finite_range fun j => |z j|).bddAbove i
  have hNM : (N : ℤ) ≤ ⨆ j, |z j| := by
    refine not_lt.mp fun hlt => ?_
    obtain ⟨h0, h1, h2⟩ := geometric_triple_linear_independence N hN (z 0) (z 1) (z 2)
      ((hM 0).trans_lt hlt) ((hM 1).trans_lt hlt) hrel
    have h3 : Finset.univ.gcd z = 0 :=
      Finset.gcd_eq_zero_iff.mpr fun i _ => by fin_cases i <;> assumption
    rw [hz] at h3
    exact one_ne_zero h3
  exact Real.log_le_log (by exact_mod_cast hN) (by exact_mod_cast hNM)

theorem counting_function_equals_square (N : ℕ) (hN : 1 ≤ N) : sup_norm_integer_vector (geometric_triple N) = (N : ℝ) ^ 2 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have h_scaled_bound_6 : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have hj : |((geometric_triple N 2 : ℤ) : ℝ)| = (N : ℝ) ^ 2 := by
    show |((((N : ℤ) ^ 2) : ℤ) : ℝ)| = _
    push_cast
    exact abs_of_nonneg (by positivity)
  refine sup_norm_equals_max_abs _ _ 2 hj fun i => ?_
  fin_cases i
  · show |(((1 : ℤ)) : ℝ)| ≤ _
    rw [Int.cast_one, abs_one]
    exact hN2
  · show |(((N : ℤ)) : ℝ)| ≤ _
    rw [Int.cast_natCast, Nat.abs_cast]
    exact h_scaled_bound_6
  · exact hj.le

theorem constant_is_one : height_bound_with_discriminant_height_and_lattice_definitions std_basis_three = 1 := by
  unfold height_bound_with_discriminant_height_and_lattice_definitions
  rw [std_basis_three_sup_row_height_zero, log_discr_is_zero]
  norm_num

theorem exists_nonvanishing_vector_with_bound (A : ℕ) :
    ∃ x : Fin 3 → ℚ, x ≠ 0 ∧
      (∀ y : Fin 3 → ℚ, y ≠ 0 → degree_weight_finsupp y ≤ A * height_bound_with_discriminant_height_and_lattice_definitions std_basis_three → y ⬝ᵥ x ≠ 0) ∧
      (A : ℝ) * height_bound_with_discriminant_height_and_lattice_definitions std_basis_three < degree_weight_finsupp x := by
  obtain ⟨N, hN, hB⟩ := exists_nat_log_exceeds_bound ((A : ℝ) * height_bound_with_discriminant_height_and_lattice_definitions std_basis_three)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  refine ⟨fun i => (geometric_triple N i : ℚ), ?_, ?_, ?_⟩
  · intro h
    have := congrFun h 0
    simp [geometric_triple] at this
  · intro y hy hyA hyx
    have := orthogonal_to_geometric_triple_height_bound N hN y hy hyx
    linarith
  · rw [log_height_eq_log_sup_norm_when_has_one (geometric_triple N) 0 (by simp [geometric_triple]), counting_function_equals_square N hN]
    exact hB.trans_le (Real.log_le_log (by linarith) (by nlinarith))

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
