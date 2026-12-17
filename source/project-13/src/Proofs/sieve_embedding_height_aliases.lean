import Proofs.sieve_bilinear_extension
import Proofs.int_sieve_bilinear_axioms
import Proofs.normed_cone_structure_laws
import Proofs.orthogonal_pair_projection
import Proofs.telescoping_integral_bounds

namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

def embedding_bounds_implies_sieve : Prop := prime_splitting_finiteness → is_sieve
def height_submultiplicative_alias : Prop := height_log_max_one_inequalities
def lift_preservation_implies_sieve : Prop := is_sieve → transcendence_height_bounds
def quadratic_form_bound_alias : Prop := wasserstein_metric_inequalities
def embedding_exists_alias : Prop := matrix_update_approximation
def approximation_implies_structure_alias : Prop := reduction_implies_step_structure
def carry_property_alias : Prop := field_update_discrepancy
def doubling_property_alias : Prop := shifted_summation_bound
def prop_chain_a_sieve_bilinear_intersection_axioms : Prop := is_sieve → transcendence_height_bounds → matrix_update_approximation → density_prime_property_implications
def prop_chain_b_sieve_bilinear_intersection_axioms : Prop := is_sieve → transcendence_height_bounds → matrix_update_approximation → reduction_implies_step_structure → base_case_nonnegativity
def prop_chain_c_sieve_bilinear_intersection_axioms : Prop := is_sieve → height_log_max_one_inequalities → modular_injectivity_and_distance
def prop_chain_d_sieve_bilinear_intersection_axioms : Prop := is_sieve → matrix_update_approximation → modular_injectivity_and_distance → top_bot_combination_bound
def prop_chain_e : Prop := is_sieve → transcendence_height_bounds → matrix_update_approximation → has_representative_structure
def orbit_distance_bound_alias_sieve_bilinear_intersection_axioms_2 : Prop := group_action_independence
def implication_chain_to_sieve_bilinear_intersection_axioms_2 : Prop := is_sieve → transcendence_height_bounds → group_action_independence → symmetric_set_action_bound
def implication_chain_to_sieve_bilinear_intersection_axioms_3 : Prop := transcendence_height_bounds → symmetric_set_action_bound → sup_norm_shift_bounds
def bilinear_convexity_bound_alias_sieve_bilinear_intersection_axioms_2 : Prop := distance_squared_lower_bounds
def implication_chain_to_sieve_bilinear_intersection_axioms_4 : Prop := matrix_update_approximation → reduction_implies_step_structure → coprime_weight_combination
def midpoint_distance_bound_alias_sieve_bilinear_intersection_axioms_2 : Prop := katet_midpoint_distance_bound
def dyadic_partition_bound_alias : Prop := recursive_finset_cardinality_interval_bound
def implication_prop_sieve_bilinear_intersection_axioms : Prop := prime_splitting_finiteness → over_existence_statement

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
open scoped NumberField BigOperators
open NumberField bounded_height_framework.height_bound_monomial_system

namespace height_log_max_one_inequalities

variable {F : Type} [Field F] [NumberField F]

theorem log_max_one_nonneg (t : ℝ) : 0 ≤ Real.log (max 1 t) :=
  Real.log_nonneg (le_max_left _ _)

theorem max_one_pos (t : ℝ) : 0 < max 1 t :=
  zero_lt_one.trans_le (le_max_left _ _)

theorem log_max_one_le_iff (t X : ℝ) : Real.log (max 1 t) ≤ X ↔ max 1 t ≤ Real.exp X :=
  Real.log_le_iff_le_exp (max_one_pos t)

theorem max_one_mul_le {a b : ℝ} (hb : 0 ≤ b) : max 1 (a * b) ≤ max 1 a * max 1 b :=
  max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) hb (max_one_pos a).le)

theorem height_mul_le_add_height_log_max_one_inequalities (x y : 𝓞 F) : log_house (x * y) ≤ log_house x + log_house y := by
  unfold log_house
  rw [← Real.log_mul (max_one_pos _).ne' (max_one_pos _).ne']
  refine Real.log_le_log (max_one_pos _) ?_
  push_cast
  exact (max_le_max le_rfl (house_mul_le _ _)).trans (max_one_mul_le (house_nonneg _))

theorem height_add_le_add_one (x y : 𝓞 F) : log_house (x + y) ≤ log_house x + log_house y + 1 := by
  unfold log_house
  have hA := le_max_left 1 (house (x : F))
  have hB := le_max_left 1 (house (y : F))
  have ha := le_max_right 1 (house (x : F))
  have hb := le_max_right 1 (house (y : F))
  have hle : max 1 (house ((x + y : 𝓞 F) : F)) ≤
      2 * (max 1 (house (x : F)) * max 1 (house (y : F))) := by
    push_cast
    refine max_le (by nlinarith) ((house_add_le _ _).trans (by nlinarith))
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (zero_lt_two : (0 : ℝ) < 2)
    linarith
  calc Real.log (max 1 (house ((x + y : 𝓞 F) : F)))
      ≤ Real.log (2 * (max 1 (house (x : F)) * max 1 (house (y : F)))) :=
        Real.log_le_log (max_one_pos _) hle
    _ = Real.log 2 + (Real.log (max 1 (house (x : F))) + Real.log (max 1 (house (y : F)))) := by
        rw [Real.log_mul two_ne_zero (mul_pos (max_one_pos _) (max_one_pos _)).ne',
          Real.log_mul (max_one_pos _).ne' (max_one_pos _).ne']
    _ ≤ _ := by linarith

theorem valuation_neg_log_house_valuation_properties (x : 𝓞 F) : log_house (-x) = log_house x := by
  unfold log_house
  push_cast
  simp only [house, map_neg, norm_neg]

theorem norm_le_house_power_degree (x : F) :
    |Algebra.norm ℚ x| ≤ house x ^ Module.finrank ℚ F := by
  rw [← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum,
    ← InfinitePlace.prod_eq_abs_norm x]
  gcongr with w
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house _ _

theorem height2_nonneg (x : 𝓞 F) : 0 ≤ normalized_norm x :=
  div_nonneg (log_max_one_nonneg _) (Nat.cast_nonneg _)

theorem norm_le_sup_norm (x : 𝓞 F) : normalized_norm x ≤ log_house x := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  unfold normalized_norm bounded_height_framework.negation_vector log_house
  rw [div_le_iff₀ hd, mul_comm, ← Real.log_pow]
  refine Real.log_le_log (max_one_pos _) (max_le (one_le_pow₀ (le_max_left _ _)) ?_)
  have hn : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ((|Algebra.norm ℚ (x : F)| : ℚ) : ℝ) := by
    rw [← Algebra.coe_norm_int]
    push_cast
    rfl
  rw [hn]
  exact (norm_le_house_power_degree (x : F)).trans
    (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _)

theorem height2_div_le {x y : 𝓞 F} (hy : y ≠ 0) (hxy : x ∣ y) : normalized_norm x ≤ normalized_norm y := by
  obtain ⟨z, rfl⟩ := hxy
  have hz : z ≠ 0 := right_ne_zero_of_mul hy
  have hN : Algebra.norm ℤ z ≠ 0 := Algebra.norm_ne_zero_iff.2 hz
  have h1 : (1 : ℝ) ≤ |((Algebra.norm ℤ z : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hN
  unfold normalized_norm bounded_height_framework.negation_vector
  refine div_le_div_of_nonneg_right (Real.log_le_log (max_one_pos _) (max_le_max le_rfl ?_))
    (Nat.cast_nonneg _)
  rw [map_mul, Int.cast_mul, abs_mul]
  exact le_mul_of_one_le_right (abs_nonneg _) h1

theorem height_int_le_exp_bound (N : ℤ) {X : ℝ} (hX : 0 ≤ X) (hN : |(N : ℝ)| ≤ Real.exp X) :
    log_house (N : 𝓞 F) ≤ X := by
  have hc : ((N : 𝓞 F) : F) = (N : F) := map_intCast (algebraMap (𝓞 F) F) N
  unfold log_house
  rw [log_max_one_le_iff, hc, house_intCast]
  exact max_le (Real.one_le_exp hX) (by exact_mod_cast hN)

theorem some_constant_nonneg : 0 ≤ complexity_bound_constant F := by
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  unfold complexity_bound_constant normalized_log_discriminant_algebraic_number_theory_minkowski
  exact add_nonneg (by positivity) (div_nonneg (Real.log_nonneg hD) (Nat.cast_nonneg _))

theorem sum_val_bound {ι : Type} [Fintype ι] (f : ι → 𝓞 F) {X : ℝ} (hX : 0 ≤ X)
    (hf : ∀ i, log_house (f i) ≤ X) : log_house (∑ i, f i) ≤ X + Real.log (Fintype.card ι + 1) := by
  have hi : ∀ i, house (f i : F) ≤ Real.exp X := fun i =>
    (le_max_right _ _).trans ((log_max_one_le_iff _ _).1 (hf i))
  have hs : house ((∑ i, f i : 𝓞 F) : F) ≤ Fintype.card ι * Real.exp X := by
    push_cast
    refine (house_sum_le_sum_house _ _).trans ?_
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hi i
  have he := Real.one_le_exp hX
  have hc : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  unfold log_house
  calc Real.log (max 1 (house ((∑ i, f i : 𝓞 F) : F)))
      ≤ Real.log ((Fintype.card ι + 1) * Real.exp X) :=
        Real.log_le_log (max_one_pos _) (max_le (by nlinarith) (by nlinarith))
    _ = X + Real.log (Fintype.card ι + 1) := by
        rw [Real.log_mul (by positivity) (Real.exp_pos X).ne', Real.log_exp, add_comm]

theorem height_prod_le_mul {ι : Type} [Fintype ι] (f : ι → 𝓞 F) {X : ℝ}
    (hf : ∀ i, log_house (f i) ≤ X) : log_house (∏ i, f i) ≤ Fintype.card ι * X := by
  classical
  have key : ∀ s : Finset ι, log_house (∏ i ∈ s, f i) ≤ s.card * X := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h1 := height_int_le_exp_bound (F := F) 1 le_rfl (by simp)
      rw [Int.cast_one] at h1
      simpa only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul] using h1
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      push_cast
      linarith [height_mul_le_add_height_log_max_one_inequalities (f a) (∏ i ∈ s, f i), hf a]
  simpa using key Finset.univ

end height_log_max_one_inequalities

open height_log_max_one_inequalities in
theorem main_result_height_submultiplicative : height_submultiplicative_alias := by
  intro F _ _ x y
  exact ⟨height2_nonneg x, norm_le_sup_norm x, height_mul_le_add_height_log_max_one_inequalities x y, height_add_le_add_one x y, valuation_neg_log_house_valuation_properties x,
    fun hy hxy => height2_div_le hy hxy, fun N X hX hN => height_int_le_exp_bound N hX hN,
    some_constant_nonneg, fun f X hX hf => ⟨sum_val_bound f hX hf, height_prod_le_mul f hf⟩⟩

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

end

section

open scoped NNReal BigOperators
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space

private theorem prime_sum_scaling {g : Nat.Primes → ℝ} {X : ℝ} (h : is_admissible_log_weight g X) {k : ℝ}
    (hk : 0 ≤ k) : is_admissible_log_weight (fun ℓ => k * g ℓ) (k * X) := by
  refine ⟨fun P => mul_nonneg hk (h.1 P), fun s => ?_⟩
  calc ∑ P ∈ s, k * g P * Real.log (P : ℕ) = k * ∑ P ∈ s, g P * Real.log (P : ℕ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun P _ => by ring
    _ ≤ k * X := mul_le_mul_of_nonneg_left (h.2 s) hk

private theorem prime_sum_monotone {g : Nat.Primes → ℝ} {X X' : ℝ} (h : is_admissible_log_weight g X) (hX : X ≤ X') :
    is_admissible_log_weight g X' :=
  ⟨h.1, fun s => (h.2 s).trans hX⟩

theorem lift_preserves_property_d_sieve_bilinear_intersection_axioms : lift_preservation_implies_sieve := by
  intro mk A n S y y' hy hy'
  obtain ⟨successor_x, ly, dyadic_divisibility⟩ := hy
  obtain ⟨h_exists_2, h_triple_obtain, hy_third_component⟩ := hy'
  have hc := S.f_is_additive.nonneg
  have hR : (1 : ℝ) ≤ S.quadratic_fourier_condition := by exact_mod_cast S.one_le
  have hη := S.h_eta_pos_3
  obtain ⟨hcol, hdist, hip⟩ := S.f_is_additive.box.box y y' S.quadratic_fourier_condition S.one_le successor_x h_exists_2 ly h_triple_obtain
  have norm_quotient_bound := A.depth_nonnegative successor_x
  have h_degree_bounds_2 := A.depth_nonnegative h_exists_2
  have h_degree_bounds := A.depth_nonnegative (successor_x.box h_exists_2)
  have nonvanishing_log_representation : Real.log (2 * S.quadratic_fourier_condition) ≤ 2 * S.quadratic_fourier_condition :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have filter_eval_clear_denominator : S.c₀ * S.quadratic_fourier_condition * Real.log (2 * S.quadratic_fourier_condition) ≤ S.entropy_bound_m := by
    calc S.c₀ * S.quadratic_fourier_condition * Real.log (2 * S.quadratic_fourier_condition) ≤ S.c₀ * S.quadratic_fourier_condition * (2 * S.quadratic_fourier_condition) := by gcongr
      _ = S.entropy_bound_m := by rw [algebraic_cocycle_data.entropy_bound_m]; ring
  have h_entropy_nonneg : 0 ≤ S.entropy_bound_m := by rw [algebraic_cocycle_data.entropy_bound_m]; positivity
  have hX : is_admissible_log_weight (fun ℓ => A.B.Sub_scaled ℓ y y') (2 * S.hensel_lift_main + S.entropy_bound_m) := prime_sum_monotone hcol (by linarith)
  have hempty := hcol.2 ∅
  rw [Finset.sum_empty] at hempty
  refine ⟨by linarith, div_nonneg (by linarith) hη.le, ?_⟩
  have z_sub_x_ne_zero : 0 < 8 * (S.quadratic_fourier_condition : ℝ) * S.η := by positivity
  have h4 : 0 < 4 * (S.quadratic_fourier_condition : ℝ) * S.η := by positivity
  have m₁ := (mk S).of_prime hX hη
  have m₂ := (mk S).ae_bound_2 hdist (prime_sum_scaling hX (k := 8 * S.quadratic_fourier_condition) (by positivity)) z_sub_x_ne_zero
  have m₃ := (mk S).ae_bound_2 hip (prime_sum_scaling hX (k := 4 * S.quadratic_fourier_condition) (by positivity)) h4
  refine (mk S).mono ((mk S).and m₁ ((mk S).and m₂ m₃)) ?_ fun P _ ⟨c₁, c₂, c₃⟩ => ?_
  · have e₈ : 2 * (8 * S.quadratic_fourier_condition * (2 * S.hensel_lift_main + S.entropy_bound_m)) / (8 * S.quadratic_fourier_condition * S.η) =
        2 * (2 * S.hensel_lift_main + S.entropy_bound_m) / S.η := by
      field_simp
    have e₄ : 2 * (4 * S.quadratic_fourier_condition * (2 * S.hensel_lift_main + S.entropy_bound_m)) / (4 * S.quadratic_fourier_condition * S.η) =
        2 * (2 * S.hensel_lift_main + S.entropy_bound_m) / S.η := by
      field_simp
    rw [e₈, e₄, algebraic_cocycle_data.sieve_constant, ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hη.le
  · have pred_trace : S.sqrt_eight_lambda_eta ^ 2 = 8 * (S.quadratic_fourier_condition : ℝ) * S.η := Real.sq_sqrt z_sub_x_ne_zero.le
    have h_sqrt_nonneg_2 : 0 ≤ S.sqrt_eight_lambda_eta := Real.sqrt_nonneg _
    have d₀ := dist_nonneg (x := A.fiber_map_x P y) (y := A.fiber_map_x P y')
    have d₁ := dist_nonneg (x := y) (y := y')
    have c₃' := c₃
    simp only [normed_smul_metric_space.inner_product_form, masking_structure.map_preserves_lattice_configuration_box_element_4] at c₃'
    refine ⟨c₁, ?_, ?_, by linarith⟩
    · exact (le_abs_self _).trans (Real.abs_le_sqrt c₂)
    · have hsq : dist y y' ^ 2 ≤ dist (A.fiber_map_x P y) (A.fiber_map_x P y') ^ 2 + S.sqrt_eight_lambda_eta ^ 2 := by linarith
      nlinarith [mul_nonneg d₀ h_sqrt_nonneg_2]

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions

variable {A : masking_structure} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

private lemma sum_diagonal_simplification (S : algebraic_cocycle_data A n) (c : σ × Fin n → ℝ) (x : σ × Fin n) :
    ∑ y, (if x.1 = y.1 then (n : ℝ) * S.κ * (|c x| * |c y|) else 0) =
      n * S.κ * |c x| * ∑ k, |c (x.1, k)| := by
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single x.1]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [↓reduceIte]
    ring
  · intro β hβ
    simp [Ne.symm hβ]

private lemma bilinear_form_bound_main_estimates_and_descent_3 (S : algebraic_cocycle_data A n) (c : σ × Fin n → ℝ) :
    atom_collection S c c ≤ n * S.κ * ∑ α, (∑ j, |c (α, j)|) ^ 2 := by
  have hκ := S.kappa_nonneg
  have step : atom_collection S c c ≤
      ∑ x, ∑ y, (if x.1 = y.1 then (n : ℝ) * S.κ * (|c x| * |c y|) else 0) := by
    unfold atom_collection
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    unfold inner_product_of_up_maps_formula
    split_ifs with h
    · have hm : ((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1 ≤ n := by
        exact_mod_cast Nat.lt_of_le_of_lt (min_le_left _ _) x.2.isLt
      have hg0 : 0 ≤ (((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1) * S.κ := by positivity
      have h_valuation_bound : (((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1) * S.κ ≤ n * S.κ :=
        mul_le_mul_of_nonneg_right hm hκ
      have hcc : c x * c y ≤ |c x| * |c y| := by rw [← abs_mul]; exact le_abs_self _
      have hab : 0 ≤ |c x| * |c y| := by positivity
      push_cast at hg0 h_valuation_bound ⊢
      nlinarith [mul_le_mul_of_nonneg_left hcc hg0, mul_le_mul_of_nonneg_right h_valuation_bound hab]
    · simp
  refine step.trans (le_of_eq ?_)
  rw [Finset.sum_congr rfl fun x _ => sum_diagonal_simplification S c x, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  dsimp only
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  ring

private lemma distance_squared_upper_bound_sieve_bilinear_intersection_axioms (S : algebraic_cocycle_data A n) (a b : σ × Fin n → ℝ≥0) :
    weighted_distance S a b ^ 2 ≤ n * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2 := by
  have key := bilinear_form_bound_main_estimates_and_descent_3 S (fun x => (a x : ℝ) - b x)
  have hR : 0 ≤ (n : ℝ) * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2 := by
    have := S.kappa_nonneg; positivity
  unfold weighted_distance
  by_cases h0 : 0 ≤ atom_collection S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x
  · rw [Real.sq_sqrt h0]; exact key
  · rw [Real.sqrt_eq_zero'.mpr (not_le.mp h0).le]; simpa using hR

private lemma distance_to_zero_bound (S : algebraic_cocycle_data A n) (a : σ × Fin n → ℝ≥0) :
    weighted_distance S a 0 ≤ √(n * S.κ) * ∑ x, (a x : ℝ) := by
  have hκ := S.kappa_nonneg
  have hsum : ∑ α, (∑ j, |(a (α, j) : ℝ) - ((0 : σ × Fin n → ℝ≥0) (α, j) : ℝ)|) ^ 2 ≤
      (∑ x, (a x : ℝ)) ^ 2 := by
    simp only [Pi.zero_apply, NNReal.coe_zero, sub_zero, NNReal.abs_eq]
    rw [Fintype.sum_prod_type]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun α _ => by positivity
  have hsq : weighted_distance S a 0 ^ 2 ≤ (√(n * S.κ) * ∑ x, (a x : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact (distance_squared_upper_bound_sieve_bilinear_intersection_axioms S a 0).trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  exact (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (by positivity) two_ne_zero).1 hsq

private lemma distance_to_self_is_zero (S : algebraic_cocycle_data A n) (a : σ × Fin n → ℝ≥0) : weighted_distance S a a = 0 := by
  simp [weighted_distance, atom_collection]

theorem quadratic_form_bound_holds : quadratic_form_bound_alias := fun S _ _ _ a b =>
  ⟨distance_squared_upper_bound_sieve_bilinear_intersection_axioms S a b, distance_to_zero_bound S a, distance_to_self_is_zero S a⟩

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant normed_smul_metric_space

theorem prop_chain_a_holds : prop_chain_a_sieve_bilinear_intersection_axioms := by
  intro h_intro_45 h_symplectic_invariance h_bound_18 A n S 𝒜 σ _ _ _ _ Z w a b y y' e e' p m m' hF hy hy' hR hR' hlt
  have L := h_intro_45 S
  obtain ⟨P, hP, ⟨h1, h2⟩, -, -, hd, hip⟩ :=
    L.sieve_bilinear_field (L.and (L.and hR hR') (h_symplectic_invariance S y y' hy hy').2.2) hlt
  obtain ⟨E, hE⟩ := hF P hP
  have d1 : dist (A.fiber_map_x P y) (S.scaled_y0 w a P E) ≤ e := h1.2 E hE
  have d2 : dist (A.fiber_map_x P y') (S.scaled_y0 w b P E) ≤ e' := h2.2 E hE
  have coroot_commutes_with_other_e : 0 ≤ e' := dist_nonneg.trans d2
  have hL := h_bound_18 S P w E hP h1.1 hE.1
  obtain ⟨hdist, hna, integrality_from_condition, h_length_bound_2⟩ := hL.metric a b
  obtain ⟨-, hnb, hmb, -⟩ := hL.metric b a
  have key : ∀ x z : (A.project_x P).M.F, |norm_from_origin x - norm_from_origin z| ≤ dist x z := fun x z => abs_dist_sub_le x z 0
  have top_val_eq : entropy_decomposition_determinant.top_val ((A.project_x P).M.Sub Unit) = 1 := (A.project_x P).mass
  have h_red : |norm_from_origin y - weighted_distance S a 0| ≤ e := by
    rw [← A.map_preserves_lattice_configuration_box_element_4 P y, ← hna]
    exact (key _ _).trans d1
  have h_sieve_weight : ∀ (x : A.M.F) (c : ℝ) (u : σ × Fin n → ℝ≥0), (S.scaled_y0 w u P E).step_mean = 0 →
      dist (A.fiber_map_x P x) (S.scaled_y0 w u P E) ≤ c → |x.step_mean| ≤ c := fun x c u hu hx => by
    have t := step_function_structure_entropy_decomposition_determinant.abs_coord_le_dist top_val_eq (A.fiber_map_x P x) (S.scaled_y0 w u P E)
    rw [A.map_preserves_lattice_configuration_box_element_3, hu, sub_zero] at t
    exact t.trans hx
  have integrality_result := h_sieve_weight y e a integrality_from_condition d1
  have eval_result := h_sieve_weight y' e' b hmb d2
  have realized_L_lipschitz : dist (A.fiber_map_x P y) (A.fiber_map_x P y') ≤ dist y y' := by
    simpa using (A.map_is_lipschitz_one_lattice_configuration_box_element P).dist_le_mul y y'
  refine ⟨?_, ?_, ?_, h_red, integrality_result⟩
  · rw [← hdist]
    have q := dist_dist_dist_le (A.fiber_map_x P y) (A.fiber_map_x P y') (S.scaled_y0 w a P E) (S.scaled_y0 w b P E)
    rw [Real.dist_eq] at q
    have q' := abs_le.1 q
    rw [abs_le]
    constructor <;> linarith [q'.1, q'.2]
  · have dist_increases := A.integral_monotone_in_distance P y y'
    rw [step_function_structure_entropy_decomposition_determinant.proj_bilinear_subtraction (show entropy_decomposition_determinant.top_val (A.M.Sub Unit) = 1 from A.top_val), ← h_length_bound_2]
    have choice_I2_lower_bound := bregman_abs_lipschitz (A.fiber_map_x P y) (A.fiber_map_x P y') (S.scaled_y0 w b P E)
    have choice_alpha_exponential_bound := bregman_abs_lipschitz (S.scaled_y0 w b P E) (A.fiber_map_x P y) (S.scaled_y0 w a P E)
    rw [dist_symm_normed_cone_structure (S.scaled_y0 w b P E) (A.fiber_map_x P y), dist_symm_normed_cone_structure (S.scaled_y0 w b P E) (S.scaled_y0 w a P E), hnb] at choice_alpha_exponential_bound
    rw [A.map_preserves_lattice_configuration_box_element_4] at choice_I2_lower_bound
    have hg : 0 ≤ weighted_distance S b 0 := Real.sqrt_nonneg _
    have m1 : norm_from_origin y * dist (A.fiber_map_x P y') (S.scaled_y0 w b P E) ≤ e' * norm_from_origin y := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d2 (norm_nonneg_normed_cone_structure_2 _)
    have double_poly_map : weighted_distance S b 0 * dist (A.fiber_map_x P y) (S.scaled_y0 w a P E) ≤ e * weighted_distance S b 0 := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d1 hg
    have implication_chain_3 : e' * norm_from_origin y ≤ e' * (weighted_distance S a 0 + e) :=
      mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 h_red).2]) coroot_commutes_with_other_e
    have H_product_rule : |y.step_mean * y'.step_mean| ≤ e * e' := by
      rw [abs_mul]
      exact mul_le_mul integrality_result eval_result (abs_nonneg _) ((abs_nonneg _).trans integrality_result)
    have aeval_ring_hom_transcendence_composite_result := abs_le.1 choice_I2_lower_bound
    have j_cusp_form_discriminant_decay := abs_le.1 choice_alpha_exponential_bound
    have h_main_implication := abs_le.1 H_product_rule
    rw [abs_le]
    constructor <;> nlinarith [aeval_ring_hom_transcendence_composite_result.1, aeval_ring_hom_transcendence_composite_result.2, j_cusp_form_discriminant_decay.1, j_cusp_form_discriminant_decay.2, h_main_implication.1, h_main_implication.2]
  · have hc : A.fiber_map_x P y.shift_by_neg_mean = (A.fiber_map_x P y).shift_by_neg_mean := by
      rw [show y.shift_by_neg_mean = y.is_unit_translation (-y.step_mean) from rfl, A.proj_translation, ← A.map_preserves_lattice_configuration_box_element_3 P y]
      rfl
    have hz : (S.scaled_y0 w a P E).shift_by_neg_mean = S.scaled_y0 w a P E := by
      rw [show (S.scaled_y0 w a P E).shift_by_neg_mean = (S.scaled_y0 w a P E).is_unit_translation (-(S.scaled_y0 w a P E).step_mean) from rfl, integrality_from_condition,
        neg_zero]
      simp
    rw [← A.map_preserves_lattice_configuration_box_element_4 P y.shift_by_neg_mean, hc, ← hna, ← hz]
    exact (key _ _).trans ((step_function_structure_entropy_decomposition_determinant.proj_distance_le_distance top_val_eq _ _).trans d1)

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space katet_metric_space

theorem main_result_module_3 : midpoint_distance_bound_alias_sieve_bilinear_intersection_axioms_2 := by
  intro X _ _ _ y z r e hr hd poly_f he
  have triangular_map : norm_from_origin y ≤ e + r := (dist_triangle y z 0).trans (add_le_add hd hr.le)
  have q0 : 0 ≤ e ^ 2 / r := by positivity
  have sq := pow_le_pow_left₀ dist_nonneg hd 2
  rw [dist_sq_formula_geodesic_square_embedding, hr] at sq
  refine (pow_le_pow_iff_left₀ dist_nonneg (by linarith) two_ne_zero).1 ?_
  rw [dist_sq_formula_geodesic_square_embedding, norm_smul_normed_cone_structure, bregman_smul_left, hr, NNReal.coe_inv, NNReal.coe_ofNat]
  have cross : r / 4 * (e ^ 2 / r) ≤ (r - norm_from_origin y / 2) * (e ^ 2 / r) :=
      mul_le_mul_of_nonneg_right (by linarith) q0
  rw [show r / 4 * (e ^ 2 / r) = e ^ 2 / 4 by field_simp] at cross
  nlinarith [sq_nonneg (r - norm_from_origin y), sq_nonneg (e ^ 2 / r)]

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

end

end
