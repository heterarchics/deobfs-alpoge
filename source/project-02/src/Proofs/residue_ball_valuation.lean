import Proofs.valuation_derivation_data

namespace bounded_height_framework.filter_structure_shift_lift_convexity.ultraproduct_valuation_hierarchy
open smooth_proper_integral_curve smooth_proper_integral_curve.derivation_interpolation_data
namespace residue_ball_properties
variable {K L : Type} [Field K] [Field L] [Algebra K L] {O : ValuationSubring L} {x y : L} {c d : K}

def R (O : ValuationSubring L) (x : L) (c : K) : Prop := O.valuation (x - algebraMap K L c) < 1

theorem sum_log_terms_bounded (hO : Over K O) (c : K) : O.valuation (algebraMap K L c) ≤ 1 := (O.valuation_le_one_iff _).2 (hO c)

theorem close_to_base_unique (hO : Over K O) (c0 : c ≠ 0) : O.valuation (algebraMap K L c) = 1 := by
  have := sum_log_terms_bounded hO c⁻¹
  rw [map_inv₀, map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 ((map_ne_zero _).2 c0))] at this
  exact le_antisymm (sum_log_terms_bounded hO c) this

theorem R.le (hO : Over K O) (h : R O x c) : O.valuation x ≤ 1 := by
  have := O.valuation.map_add_le (le_of_lt h) (sum_log_terms_bounded hO c)
  rwa [sub_add_cancel] at this

theorem R.eq (hO : Over K O) (h : R O x c) (c0 : c ≠ 0) : O.valuation x = 1 := by
  have := O.valuation.map_add_eq_of_lt_right (lt_of_lt_of_eq h (close_to_base_unique hO c0).symm)
  rwa [sub_add_cancel, close_to_base_unique hO c0] at this

theorem R.const (c : K) : R O (algebraMap K L c) c := by simp [R]

theorem R.add (h : R O x c) (h' : R O y d) : R O (x + y) (c + d) := by
  have := O.valuation.map_add_lt h h'
  rwa [R, map_add, add_sub_add_comm]

theorem R.mul (hO : Over K O) (h : R O x c) (h' : R O y d) : R O (x * y) (c * d) := by
  have e : x * y - algebraMap K L (c * d) =
      x * (y - algebraMap K L d) + algebraMap K L d * (x - algebraMap K L c) := by rw [map_mul]; ring
  rw [R, e]
  refine O.valuation.map_add_lt ?_ ?_ <;> rw [map_mul]
  · exact (mul_le_of_le_one_left' (h.le hO)).trans_lt h'
  · exact (mul_le_of_le_one_left' (sum_log_terms_bounded hO d)).trans_lt h

theorem R.pow (hO : Over K O) (h : R O x c) (n : ℕ) : R O (x ^ n) (c ^ n) := by
  induction n with
  | zero => simp [R]
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul hO h

theorem R.unique_2 (hO : Over K O) (h : R O x c) (h' : R O x d) : c = d := by
  by_contra ne
  have := O.valuation.map_sub_lt h' h
  rw [sub_sub_sub_cancel_left, ← map_sub, close_to_base_unique hO (sub_ne_zero.2 ne)] at this
  exact lt_irrefl _ this

theorem R.one_inv_x (hO : Over K O) (h : R O x c) (c0 : c ≠ 0) : R O x⁻¹ c⁻¹ := by
  have v := h.eq hO c0
  have x0 : x ≠ 0 := fun z => by simp [z] at v
  have c1 : algebraMap K L c ≠ 0 := (map_ne_zero _).2 c0
  have e : x⁻¹ - algebraMap K L c⁻¹ = -(x - algebraMap K L c) / (x * algebraMap K L c) := by
    rw [map_inv₀]; field_simp; ring
  rwa [R, e, map_div₀, map_mul, v, close_to_base_unique hO c0, mul_one, div_one, Valuation.map_neg]

theorem norm_closure (hO : O ∈ nonempty_extension_existence_valuation_ideal_multiplicative_properties K L) {β : ℕ+ → Set K} (hβ : norm_structure_extended_scheme_height_properties β) : norm_structure_extended_scheme_height_properties fun N => {x | ∃ c ∈ β N, R O x c} where
  mono := fun M N _ ⟨c, m, r⟩ => ⟨c, hβ.mono M N m, r⟩
  mul := fun M N _ ⟨c, m, r⟩ _ ⟨d, m', r'⟩ => ⟨_, hβ.mul M N c m d m', r.mul hO.1 r'⟩
  add := fun M N _ ⟨c, m, r⟩ _ ⟨d, m', r'⟩ => ⟨_, hβ.add M N c m d m', r.add r'⟩
  inv := fun N => ⟨_, hβ.inv N, by simp [R]⟩
  total := fun x => by
    have z : (0 : K) ∈ β 1 := by simpa using hβ.total 0
    by_cases m : x ∈ O
    · obtain ⟨c, r⟩ := hO.2 x m
      by_cases c0 : c = 0
      · exact .inl ⟨c, c0 ▸ z, r⟩
      · exact (hβ.total c).imp (fun m => ⟨c, m, r⟩) fun m => ⟨_, m, R.one_inv_x hO.1 r c0⟩
    · refine .inr ⟨0, z, ?_⟩
      rw [R, map_zero, sub_zero, map_inv₀]
      exact inv_lt_one_of_one_lt₀ (not_le.1 fun c => m ((O.valuation_le_one_iff _).1 c))

variable {n₁ n₂ n₃ n₄ k k' : ℕ} {A : Fin n₁ → L} {B : Fin n₂ → L} {A' : Fin n₃ → L} {B' : Fin n₄ → L}

theorem loc_scale {b : Set L} {μ ν μ' ν' : L} (h : Le b k k' 1 A B A' B') (m : μ ≠ 0) (n : ν' ≠ 0) :
    Le b k k' (ν ^ k' * μ' ^ k / (μ ^ k' * ν' ^ k)) (fun i => μ * A i) (fun i => ν * B i) (fun i => μ' * A' i)
      fun i => ν' * B' i := by
  obtain ⟨j, i', H⟩ := h
  refine ⟨j, i', fun i j' => ?_⟩
  obtain ⟨G, hG, e⟩ := H i j'
  refine ⟨G, hG, ?_⟩
  rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero (pow_ne_zero _ m) (pow_ne_zero _ n))]
  simp only [mul_pow]
  linear_combination ν ^ k' * μ' ^ k * μ ^ k' * ν' ^ k * e

theorem mem_3 {ρ : L} (h : Le O k k' ρ A B A' B') {i j'} (hA : O.valuation (A i) = 1) (hB' : O.valuation (B' j') = 1)
    (hB : ∀ j, O.valuation (B j) ≤ 1) (hA' : ∀ j, O.valuation (A' j) ≤ 1) : O.valuation ρ ≤ 1 := by
  obtain ⟨j, i', H⟩ := h
  obtain ⟨G, hG, e⟩ := H i j'
  have := congrArg O.valuation e
  simp only [map_mul, map_pow, hA, hB', one_pow, mul_one] at this
  rw [this]
  exact mul_le_one' ((O.valuation_le_one_iff _).2 hG) (mul_le_one' (pow_le_one' (hB j) _) (pow_le_one' (hA' i') _))

theorem exists_scaling_with_relation (hO : Over K O) {a : Fin n₁ → K} (h : reduction_data_structure_perturbed_var_map_bounds O A a) : ∃ μ ≠ 0, (∀ i, R O (μ * A i) (a i)) ∧
    ∃ i, O.valuation (μ * A i) = 1 := by
  obtain ⟨a0, μ, H⟩ := h
  obtain ⟨i, hi⟩ := Function.ne_iff.1 a0
  have v := R.eq hO (H i) hi
  exact ⟨μ, fun z => by simp [z] at v, H, i, v⟩

end residue_ball_properties
open residue_ball_properties

theorem main_implication_ultraproduct_valuation_hierarchy (_h : condition_level_3_ultraproduct_valuation_hierarchy) : main_estimate_property := by
  intro K L _ _ _ n₁ n₂ n₃ n₄ k k' N A B A' B' a b a' b' O hO ha hb ha' hb' l₁ l₂ H
  have o : Over K O := hO.1
  obtain ⟨μ, mu_is_nonzero, valuation_subalgebra_aeval, _, twisted_action_on_triple⟩ := exists_scaling_with_relation o ha
  obtain ⟨ν, weight_bound_mul, bool_flag_fin4, _, ub⟩ := exists_scaling_with_relation o hb
  obtain ⟨μ', h_mu_exists, ra', _, scaling_relation⟩ := exists_scaling_with_relation o ha'
  obtain ⟨ν', h_scaling_relation, rb', _, ub'⟩ := exists_scaling_with_relation o hb'
  have v₁ := mem_3 (loc_scale (ν := ν) (μ' := μ') l₁ mu_is_nonzero h_scaling_relation) twisted_action_on_triple ub' (fun j => (bool_flag_fin4 j).le o) fun j => (ra' j).le o
  have v₂ := mem_3 (loc_scale (ν := ν') (μ' := μ) l₂ h_mu_exists weight_bound_mul) scaling_relation ub (fun j => (rb' j).le o) fun j => (valuation_subalgebra_aeval j).le o
  obtain ⟨l, nat_literal_bound⟩ := hO.2 _ ((O.valuation_le_one_iff _).1 v₁)
  refine ⟨l, fun z => ?_, fun β hβ => ?_⟩
  · rw [z, map_zero, sub_zero] at nat_literal_bound
    have := (mul_le_of_le_one_left' v₂).trans_lt nat_literal_bound
    rw [← map_mul, show ν' ^ k * μ ^ k' / (μ' ^ k * ν ^ k') * (ν ^ k' * μ' ^ k / (μ ^ k' * ν' ^ k)) = 1 by
      field_simp, map_one] at this
    exact lt_irrefl _ this
  obtain ⟨j, i', e⟩ := loc_scale (ν := ν) (μ' := μ') (H _ (norm_closure hO hβ)) mu_is_nonzero h_scaling_relation
  refine ⟨j, i', fun i j' => ?_⟩
  obtain ⟨G, ⟨c, m, r⟩, e⟩ := e i j'
  have r₁ := R.mul o nat_literal_bound (((valuation_subalgebra_aeval i).pow o k').mul o ((rb' j').pow o k))
  rw [e] at r₁
  exact ⟨c, m, r₁.unique_2 o (r.mul o (((bool_flag_fin4 j).pow o k').mul o ((ra' i').pow o k)))⟩

end bounded_height_framework.filter_structure_shift_lift_convexity.ultraproduct_valuation_hierarchy
