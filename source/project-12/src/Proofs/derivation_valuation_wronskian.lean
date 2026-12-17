import Proofs.diophantine_valuation_bounds

noncomputable section

namespace bounded_height_framework.valuation_family_main_theorem

open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework IntermediateField

namespace derivation_wronskian_valuation_bounds

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem valuation_embedding_unit {u : Valuation F Γ} (hu : theory_with_continuous_lub K u) {c : K} (hc : c ≠ 0) :
    u (algebraMap K F c) = 1 := by
  have h0 : u (algebraMap K F c) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (map_ne_zero _).2 hc
  have hl := hu.1 (algebraMap K F c)
  have ho := hu.2 c
  obtain ⟨g, hg⟩ := WithZero.ne_zero_iff_exists.mp h0
  rw [← hg] at hl ho ⊢
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  rw [← WithZero.coe_one, WithZero.coe_inj]
  have h2 : ofLex (Multiplicative.toAdd g) = 0 := Prod.ext hl (by simpa using ho)
  have h3 : Multiplicative.toAdd g = 0 := by simpa using congrArg toLex h2
  simpa using congrArg Multiplicative.ofAdd h3

theorem valuation_trivial_on_naturals [CharZero K] {u : Valuation F Γ} (hu : theory_with_continuous_lub K u) {n : ℕ} (hn : n ≠ 0) :
    u (n : F) = 1 := by
  rw [← map_natCast (algebraMap K F)]
  exact valuation_embedding_unit hu (Nat.cast_ne_zero.2 hn)

variable (D : Derivation K F F)

theorem derivation_base_scalar_pullout (c : K) (x : F) : D (algebraMap K F c * x) = algebraMap K F c * D x := by
  rw [Derivation.leibniz, D.map_algebraMap, smul_zero, add_zero, smul_eq_mul]

theorem derivation_power_eight (x : F) : D (x ^ 8) = 8 * x ^ 7 * D x := by
  rw [Derivation.leibniz_pow]; simp [nsmul_eq_mul, smul_eq_mul]; ring

theorem derivation_power_five (x : F) : D (x ^ 5) = 5 * x ^ 4 * D x := by
  rw [Derivation.leibniz_pow]; simp [nsmul_eq_mul, smul_eq_mul]; ring

theorem hasse_derivative_mul (x y : F) : D (x * y) = x * D y + y * D x := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

theorem wronskian_proportionality (hF : derivation_kernel_condition D) {x y : F} (hx : x ≠ 0) (h : x * D y = y * D x) :
    ∃ r : K, y = algebraMap K F r * x := by
  have hD : D (y / x) = 0 := by
    have e : y = y / x * x := by field_simp
    have e2 := congrArg D e
    rw [hasse_derivative_mul] at e2
    have : x * (y / x * D x + x * D (y / x) - D y) = 0 := by rw [← e2]; ring
    have ratio_bilinear_derivation_difference : x * (y / x) = y := by field_simp
    have h5 : x * x * D (y / x) = 0 := by linear_combination this + h - D x * ratio_bilinear_derivation_difference
    simpa [hx] using h5
  obtain ⟨r, hr⟩ := hF.ker _ hD
  exact ⟨r, by rw [← hr]; field_simp⟩

theorem char_zero_inherited [CharZero K] : CharZero F :=
  charZero_of_injective_algebraMap (algebraMap K F).injective

theorem valuation_order_bound_derivation_wronskian_valuation_bounds_2 {a b : Γ} (hb : b ≠ 0) (h : b * a ≤ b) : a ≤ 1 :=
  calc a = b⁻¹ * (b * a) := by rw [inv_mul_cancel_left₀ hb]
    _ ≤ b⁻¹ * b := mul_le_mul_of_nonneg_left h zero_le
    _ = 1 := inv_mul_cancel₀ hb

def jac_times_prod (g : K) (x y z : F) : F := (x * D y - y * D x) / (algebraMap K F g * z ^ 7)


theorem derivative_of_eighth_power_sum_derivation_wronskian_valuation_bounds_2 [CharZero K] {α β γ : K} {x y z : F}
    (h : algebraMap K F α * x ^ 8 + algebraMap K F β * y ^ 8 + algebraMap K F γ * z ^ 8 = 0) :
    algebraMap K F α * x ^ 7 * D x + algebraMap K F β * y ^ 7 * D y
      + algebraMap K F γ * z ^ 7 * D z = 0 := by
  have := char_zero_inherited (K := K) (F := F)
  have h1 := congrArg D h
  rw [map_zero, map_add, map_add, derivation_base_scalar_pullout, derivation_base_scalar_pullout, derivation_base_scalar_pullout, derivation_power_eight, derivation_power_eight, derivation_power_eight] at h1
  have z_sub_x_ne_zero : (8 : F) ≠ 0 := by norm_num
  apply mul_left_cancel₀ z_sub_x_ne_zero
  linear_combination h1

theorem wronskian_ratio_cyclic_symmetry [CharZero K] {α β γ : K} (hα : α ≠ 0) (hγ : γ ≠ 0) {x y z : F} (hx : x ≠ 0)
    (hz : z ≠ 0)
    (h : algebraMap K F α * x ^ 8 + algebraMap K F β * y ^ 8 + algebraMap K F γ * z ^ 8 = 0) :
    jac_times_prod D γ x y z = jac_times_prod D α y z x := by
  have e1 := derivative_of_eighth_power_sum_derivation_wronskian_valuation_bounds_2 D h
  unfold jac_times_prod
  rw [div_eq_div_iff (mul_ne_zero ((map_ne_zero _).2 hγ) (pow_ne_zero _ hz))
    (mul_ne_zero ((map_ne_zero _).2 hα) (pow_ne_zero _ hx))]
  linear_combination (-y) * e1 + D y * h

theorem eighth_power_sum_cyclic_reorder {α β γ : K} {x y z : F}
    (h : algebraMap K F α * x ^ 8 + algebraMap K F β * y ^ 8 + algebraMap K F γ * z ^ 8 = 0) :
    algebraMap K F β * y ^ 8 + algebraMap K F γ * z ^ 8 + algebraMap K F α * x ^ 8 = 0 := by
  linear_combination h

theorem wronskian_ratio_scaling (g : K) {h : F} (hh : h ≠ 0) (x y z : F) :
    jac_times_prod D g (h * x) (h * y) (h * z) = jac_times_prod D g x y z / h ^ 5 := by
  unfold jac_times_prod
  rw [hasse_derivative_mul, hasse_derivative_mul]
  have e : h * x * (h * D y + y * D h) - h * y * (h * D x + x * D h)
      = h ^ 2 * (x * D y - y * D x) := by ring
  rw [e, mul_pow]
  field_simp

theorem wronskian_ratio_valuation_bound_unit {u : Valuation F Γ} (hu : theory_with_continuous_lub K u) (hreg : ∀ g, u g ≤ 1 → u (D g) ≤ 1)
    {g : K} (hg : g ≠ 0) {x y : F} (hx : u x ≤ 1) (hy : u y ≤ 1) : u (jac_times_prod D g x y 1) ≤ 1 := by
  unfold jac_times_prod
  rw [one_pow, mul_one, map_div₀, valuation_embedding_unit hu hg, div_one]
  apply Valuation.map_sub_le
  · rw [map_mul]; exact mul_le_one' hx (hreg y hy)
  · rw [map_mul]; exact mul_le_one' hy (hreg x hx)

theorem wronskian_ratio_valuation_bound {u : Valuation F Γ} (hu : theory_with_continuous_lub K u) (hreg : ∀ g, u g ≤ 1 → u (D g) ≤ 1)
    {γ : K} (hγ : γ ≠ 0) {x y z : F} (hz : z ≠ 0) (hxz : u x ≤ u z) (hyz : u y ≤ u z) :
    u (jac_times_prod D γ x y z * x ^ 5) ≤ 1 ∧ u (jac_times_prod D γ x y z * y ^ 5) ≤ 1 ∧
      u (jac_times_prod D γ x y z * z ^ 5) ≤ 1 := by
  have u_ne_zero_3 : u z ≠ 0 := (Valuation.ne_zero_iff u).2 hz
  obtain ⟨x', rfl⟩ : ∃ x', x = z * x' := ⟨x / z, by field_simp⟩
  obtain ⟨y', rfl⟩ : ∃ y', y = z * y' := ⟨y / z, by field_simp⟩
  have hx1 : u x' ≤ 1 := valuation_order_bound_derivation_wronskian_valuation_bounds_2 u_ne_zero_3 (by rw [← map_mul]; exact hxz)
  have hy1 : u y' ≤ 1 := valuation_order_bound_derivation_wronskian_valuation_bounds_2 u_ne_zero_3 (by rw [← map_mul]; exact hyz)
  have pair_sup : jac_times_prod D γ (z * x') (z * y') z = jac_times_prod D γ x' y' 1 / z ^ 5 := by
    rw [← wronskian_ratio_scaling D γ hz, mul_one]
  have hp := wronskian_ratio_valuation_bound_unit D hu hreg hγ hx1 hy1
  have bounded_height_and_index_main_implication : ∀ a c : F, a / z ^ 5 * (z * c) ^ 5 = a * c ^ 5 := by
    intro a c; rw [mul_pow]; field_simp
  refine ⟨?_, ?_, ?_⟩
  · rw [pair_sup, bounded_height_and_index_main_implication, map_mul, map_pow]
    exact mul_le_one' hp (pow_le_one' hx1 _)
  · rw [pair_sup, bounded_height_and_index_main_implication, map_mul, map_pow]
    exact mul_le_one' hp (pow_le_one' hy1 _)
  · rw [pair_sup, div_mul_cancel₀ _ (pow_ne_zero _ hz)]
    exact hp

theorem wronskian_valuation_bound_with_eighth_power [CharZero K] {u : Valuation F Γ} (hu : theory_with_continuous_lub K u)
    (hreg : ∀ g, u g ≤ 1 → u (D g) ≤ 1) {α β γ : K} (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0)
    {x y z : F} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (h : algebraMap K F α * x ^ 8 + algebraMap K F β * y ^ 8 + algebraMap K F γ * z ^ 8 = 0) :
    u (jac_times_prod D γ x y z * x ^ 5) ≤ 1 ∧ u (jac_times_prod D γ x y z * y ^ 5) ≤ 1 ∧
      u (jac_times_prod D γ x y z * z ^ 5) ≤ 1 := by
  have c1 := wronskian_ratio_cyclic_symmetry D hα hγ hx hz h
  have c2 := wronskian_ratio_cyclic_symmetry D hβ hα hy hx (eighth_power_sum_cyclic_reorder h)
  rcases le_total (u x) (u z) with hxz | hzx
  · rcases le_total (u y) (u z) with hyz | hzy
    · exact wronskian_ratio_valuation_bound D hu hreg hγ hz hxz hyz
    · have := wronskian_ratio_valuation_bound D hu hreg hβ hy hzy (hxz.trans hzy) (x := z) (y := x) (z := y)
      rw [c1, c2]; exact ⟨this.2.1, this.2.2, this.1⟩
  · rcases le_total (u y) (u x) with hyx | hxy
    · have := wronskian_ratio_valuation_bound D hu hreg hα hx hyx hzx (x := y) (y := z) (z := x)
      rw [c1]; exact ⟨this.2.2, this.1, this.2.1⟩
    · have := wronskian_ratio_valuation_bound D hu hreg hβ hy (hzx.trans hxy) hxy (x := z) (y := x) (z := y)
      rw [c1, c2]; exact ⟨this.2.1, this.2.2, this.1⟩

theorem main_comparison [CharZero K] (hF : derivation_kernel_condition D) {α β γ : K} (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0)
    {x y z : F} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (h : algebraMap K F α * x ^ 8 + algebraMap K F β * y ^ 8 + algebraMap K F γ * z ^ 8 = 0) :
    x * D y = y * D x ∧ y * D z = z * D y := by
  have := char_zero_inherited (K := K) (F := F)
  have key : jac_times_prod D γ x y z = 0 := by
    by_contra kernel_nonzero_3
    obtain ⟨product_le_c_m_sq_both_le_m, from_membership⟩ := hF.const (jac_times_prod D γ x y z * x ^ 5)
      (fun u hu => (wronskian_valuation_bound_with_eighth_power D hu (hF.reg u hu) hα hβ hγ hx hy hz h).1)
    obtain ⟨product_le_c_m_sq_one_le_cm, transfer_prop_a⟩ := hF.const (jac_times_prod D γ x y z * y ^ 5)
      (fun u hu => (wronskian_valuation_bound_with_eighth_power D hu (hF.reg u hu) hα hβ hγ hx hy hz h).2.1)
    have e : algebraMap K F product_le_c_m_sq_both_le_m * y ^ 5 = algebraMap K F product_le_c_m_sq_one_le_cm * x ^ 5 := by
      rw [← from_membership, ← transfer_prop_a]; ring
    have e' := congrArg D e
    rw [derivation_base_scalar_pullout, derivation_base_scalar_pullout, derivation_power_five, derivation_power_five] at e'
    have hk : algebraMap K F product_le_c_m_sq_both_le_m ≠ 0 := by
      rw [← from_membership]; exact mul_ne_zero kernel_nonzero_3 (pow_ne_zero _ hx)
    have h0 : (5 : F) * algebraMap K F product_le_c_m_sq_both_le_m * y ^ 4 * (x * D y - y * D x) = 0 := by
      linear_combination x * e' - 5 * D x * e
    have h1 : x * D y - y * D x = 0 := by
      simpa [hk, hy] using h0
    exact kernel_nonzero_3 (by unfold jac_times_prod; rw [h1, zero_div])
  have hd : ∀ (g : K) (a b c : F), g ≠ 0 → c ≠ 0 → jac_times_prod D g a b c = 0 → a * D b = b * D a := by
    intro g a b c hg hc hp
    unfold jac_times_prod at hp
    rw [div_eq_zero_iff, or_iff_left (mul_ne_zero ((map_ne_zero _).2 hg) (pow_ne_zero _ hc))] at hp
    exact sub_eq_zero.1 hp
  exact ⟨hd γ x y z hγ hz key, hd α y z x hα hx (by rw [← wronskian_ratio_cyclic_symmetry D hα hγ hx hz h]; exact key)⟩

def U (c : Fin 4 → K) (a : Fin 4 → F) (i : Fin 4) : F := algebraMap K F (c i) * a i ^ 8

theorem combined_construction [CharZero K] (hF : derivation_kernel_condition D) (c : Fin 4 → K) (a : Fin 4 → F)
    (hc : ∀ i, c i ≠ 0 ∧ a i ≠ 0) (hoff : ∀ i j, i ≠ j → U c a i + U c a j ≠ 0)
    {i j k l : Fin 4} (hij : i ≠ j) (hcov : ∀ p, p = i ∨ p = j ∨ p = k ∨ p = l)
    (hsum : U c a i + U c a j + U c a k + U c a l = 0) (intertwining_structured_decomposition_partition_3 : pairwise_wronskian D a i j = 0) :
    ∀ p q, pairwise_wronskian D a p q = 0 := by
  unfold pairwise_wronskian at intertwining_structured_decomposition_partition_3
  obtain ⟨r, hr⟩ := wronskian_proportionality D hF (hc i).2 (sub_eq_zero.1 intertwining_structured_decomposition_partition_3)
  have kernel_nonzero_3 : c i + c j * r ^ 8 ≠ 0 := by
    intro h0
    apply hoff i j hij
    unfold U
    rw [hr, show c i = -(c j * r ^ 8) by linear_combination h0]
    simp only [map_neg, map_mul, map_pow]; ring
  have h3 : algebraMap K F (c i + c j * r ^ 8) * a i ^ 8 + algebraMap K F (c k) * a k ^ 8
      + algebraMap K F (c l) * a l ^ 8 = 0 := by
    unfold U at hsum
    rw [hr] at hsum
    simp only [map_add, map_mul, map_pow] at hsum ⊢
    linear_combination hsum
  have t1 := main_comparison D hF kernel_nonzero_3 (hc k).1 (hc l).1 (hc i).2 (hc k).2 (hc l).2 h3
  have t2 := main_comparison D hF (hc l).1 kernel_nonzero_3 (hc k).1 (hc l).2 (hc i).2 (hc k).2
    (by linear_combination h3)
  have cubic_diophantine_bound_for_helper_fn : ∀ p, a i * D (a p) = a p * D (a i) := by
    intro p
    rcases hcov p with rfl | rfl | rfl | rfl
    · rfl
    · rw [hr, derivation_base_scalar_pullout]; ring
    · exact t1.1
    · exact t2.1.symm
  intro p q
  unfold pairwise_wronskian
  have h5 : a i * (a p * D (a q) - a q * D (a p)) = 0 := by
    linear_combination a p * cubic_diophantine_bound_for_helper_fn q - a q * cubic_diophantine_bound_for_helper_fn p
  simpa [(hc i).2] using h5

theorem pairwise_vanishing_full_sum [CharZero K] (hF : derivation_kernel_condition D) (c : Fin 4 → K) (a : Fin 4 → F)
    (hc : ∀ i, c i ≠ 0 ∧ a i ≠ 0) (hoff : ∀ i j, i ≠ j → U c a i + U c a j ≠ 0)
    (hsum : ∑ i, U c a i = 0) {i j : Fin 4} (hij : i ≠ j) (intertwining_structured_decomposition_partition_3 : pairwise_wronskian D a i j = 0) :
    ∀ p q, pairwise_wronskian D a p q = 0 := by
  rw [Fin.sum_univ_four] at hsum
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at intertwining_structured_decomposition_partition_3 hij ⊢ <;>
  first
    | exact absurd rfl hij
    | exact combined_construction D hF c a hc hoff (k := 0) (l := 1) (by decide) (by decide)
        (by linear_combination hsum) intertwining_structured_decomposition_partition_3
    | exact combined_construction D hF c a hc hoff (k := 0) (l := 2) (by decide) (by decide)
        (by linear_combination hsum) intertwining_structured_decomposition_partition_3
    | exact combined_construction D hF c a hc hoff (k := 0) (l := 3) (by decide) (by decide)
        (by linear_combination hsum) intertwining_structured_decomposition_partition_3
    | exact combined_construction D hF c a hc hoff (k := 1) (l := 2) (by decide) (by decide)
        (by linear_combination hsum) intertwining_structured_decomposition_partition_3
    | exact combined_construction D hF c a hc hoff (k := 1) (l := 3) (by decide) (by decide)
        (by linear_combination hsum) intertwining_structured_decomposition_partition_3
    | exact combined_construction D hF c a hc hoff (k := 2) (l := 3) (by decide) (by decide)
        (by linear_combination hsum) intertwining_structured_decomposition_partition_3

def second_order_wronskian (x y z : F) : F :=
  x * (D y * D (D z) - D z * D (D y)) - y * (D x * D (D z) - D z * D (D x)) +
    z * (D x * D (D y) - D y * D (D x))

def t_times_derivative (t : F) : F := t * D t

def seven_deriv_sq_plus_t_second_deriv (t : F) : F := 7 * D t ^ 2 + t * D (D t)

def squared_wronskian_determinant (x y z : F) : F :=
  x ^ 2 * (t_times_derivative D y * seven_deriv_sq_plus_t_second_deriv D z - t_times_derivative D z * seven_deriv_sq_plus_t_second_deriv D y) - y ^ 2 * (t_times_derivative D x * seven_deriv_sq_plus_t_second_deriv D z - t_times_derivative D z * seven_deriv_sq_plus_t_second_deriv D x) +
    z ^ 2 * (t_times_derivative D x * seven_deriv_sq_plus_t_second_deriv D y - t_times_derivative D y * seven_deriv_sq_plus_t_second_deriv D x)

theorem derivative_of_seventh_power (x : F) : D (x ^ 7) = 7 * x ^ 6 * D x := by
  rw [Derivation.leibniz_pow]; simp [nsmul_eq_mul, smul_eq_mul]; ring

theorem derivative_of_scalar_times_eighth_power (c : K) (x : F) :
    D (algebraMap K F c * x ^ 8) = algebraMap K F (8 * c) * (x ^ 7 * D x) := by
  rw [derivation_base_scalar_pullout, derivation_power_eight, map_mul, map_ofNat]; ring

theorem derivative_of_scalar_times_x7_Dx (c : K) (x : F) : D (algebraMap K F (8 * c) * (x ^ 7 * D x)) =
    algebraMap K F (8 * c) * (x ^ 7 * D (D x) + D x * (7 * x ^ 6 * D x)) := by
  rw [derivation_base_scalar_pullout, hasse_derivative_mul, derivative_of_seventh_power]

theorem D_scaled_eighth_powers (complex_structure_from_tree cayley_transform_cayley_transform_exponential char_zero_extension : K) (x y z : F) :
    second_order_wronskian D (algebraMap K F complex_structure_from_tree * x ^ 8) (algebraMap K F cayley_transform_cayley_transform_exponential * y ^ 8) (algebraMap K F char_zero_extension * z ^ 8) =
      64 * algebraMap K F (complex_structure_from_tree * cayley_transform_cayley_transform_exponential * char_zero_extension) * (x * y * z) ^ 6 * squared_wronskian_determinant D x y z := by
  unfold second_order_wronskian squared_wronskian_determinant t_times_derivative seven_deriv_sq_plus_t_second_deriv
  rw [derivative_of_scalar_times_eighth_power, derivative_of_scalar_times_eighth_power, derivative_of_scalar_times_eighth_power, derivative_of_scalar_times_x7_Dx, derivative_of_scalar_times_x7_Dx, derivative_of_scalar_times_x7_Dx]
  simp only [map_mul, map_ofNat]
  ring

theorem D_sum_zero_relations (x0 x1 C0prime_lower_bound n0_cubed_le_n : F) (h : x0 + x1 + C0prime_lower_bound + n0_cubed_le_n = 0) :
    second_order_wronskian D x0 x1 n0_cubed_le_n = -second_order_wronskian D x0 x1 C0prime_lower_bound ∧ second_order_wronskian D x0 C0prime_lower_bound n0_cubed_le_n = second_order_wronskian D x0 x1 C0prime_lower_bound ∧
      second_order_wronskian D x1 C0prime_lower_bound n0_cubed_le_n = -second_order_wronskian D x0 x1 C0prime_lower_bound := by
  rw [show n0_cubed_le_n = -(x0 + x1 + C0prime_lower_bound) by linear_combination h]
  unfold second_order_wronskian
  simp only [map_neg, map_add]
  refine ⟨by ring, by ring, by ring⟩

theorem D_homogeneous_degree_six (h x y z : F) : squared_wronskian_determinant D (h * x) (h * y) (h * z) = h ^ 6 * squared_wronskian_determinant D x y z := by
  unfold squared_wronskian_determinant t_times_derivative seven_deriv_sq_plus_t_second_deriv
  simp only [hasse_derivative_mul, map_add]
  ring

theorem D_expansion (x y z : F) : squared_wronskian_determinant D x y z =
    x ^ 2 * (t_times_derivative D y * seven_deriv_sq_plus_t_second_deriv D z) + -(x ^ 2 * (t_times_derivative D z * seven_deriv_sq_plus_t_second_deriv D y)) + -(y ^ 2 * (t_times_derivative D x * seven_deriv_sq_plus_t_second_deriv D z)) +
      y ^ 2 * (t_times_derivative D z * seven_deriv_sq_plus_t_second_deriv D x) + z ^ 2 * (t_times_derivative D x * seven_deriv_sq_plus_t_second_deriv D y) + -(z ^ 2 * (t_times_derivative D y * seven_deriv_sq_plus_t_second_deriv D x)) := by
  unfold squared_wronskian_determinant; ring

theorem valuation_sum_six_terms_leq (u : Valuation F Γ) {M : Γ} (t1 t2 bound_on_bind_one_pow_lie_lattice_entry_bounds norm_of_four_lt_t height_decrease_and_nor_bound_conclusion relation_implies_algebraicity_lie_lattice_entry_bounds : F) (h1 : u t1 ≤ M)
    (h2 : u t2 ≤ M) (h3 : u bound_on_bind_one_pow_lie_lattice_entry_bounds ≤ M) (h4 : u norm_of_four_lt_t ≤ M) (h5 : u height_decrease_and_nor_bound_conclusion ≤ M) (reduction_coordinate_height_dichotomy : u relation_implies_algebraicity_lie_lattice_entry_bounds ≤ M) :
    u (t1 + -t2 + -bound_on_bind_one_pow_lie_lattice_entry_bounds + norm_of_four_lt_t + height_decrease_and_nor_bound_conclusion + -relation_implies_algebraicity_lie_lattice_entry_bounds) ≤ M := by
  rw [← Valuation.map_neg u t2, ← Valuation.map_neg u bound_on_bind_one_pow_lie_lattice_entry_bounds, ← Valuation.map_neg u relation_implies_algebraicity_lie_lattice_entry_bounds] at *
  exact u.map_add_le (u.map_add_le (u.map_add_le (u.map_add_le (u.map_add_le h1 h2) h3) h4) h5) reduction_coordinate_height_dichotomy

theorem valuation_sum_six_terms_lt (u : Valuation F Γ) {M : Γ} (t1 t2 bound_on_bind_one_pow_lie_lattice_entry_bounds norm_of_four_lt_t height_decrease_and_nor_bound_conclusion relation_implies_algebraicity_lie_lattice_entry_bounds : F) (h1 : u t1 < M)
    (h2 : u t2 < M) (h3 : u bound_on_bind_one_pow_lie_lattice_entry_bounds < M) (h4 : u norm_of_four_lt_t < M) (h5 : u height_decrease_and_nor_bound_conclusion < M) (reduction_coordinate_height_dichotomy : u relation_implies_algebraicity_lie_lattice_entry_bounds < M) :
    u (t1 + -t2 + -bound_on_bind_one_pow_lie_lattice_entry_bounds + norm_of_four_lt_t + height_decrease_and_nor_bound_conclusion + -relation_implies_algebraicity_lie_lattice_entry_bounds) < M := by
  rw [← Valuation.map_neg u t2, ← Valuation.map_neg u bound_on_bind_one_pow_lie_lattice_entry_bounds, ← Valuation.map_neg u relation_implies_algebraicity_lie_lattice_entry_bounds] at *
  exact u.map_add_lt (u.map_add_lt (u.map_add_lt (u.map_add_lt (u.map_add_lt h1 h2) h3) h4) h5) reduction_coordinate_height_dichotomy

theorem valuation_p2_bound [CharZero K] {u : Valuation F Γ} (hu : theory_with_continuous_lub K u)
    (hreg : ∀ g, u g ≤ 1 → u (D g) ≤ 1) {p q r : F} (hp : u p ≤ 1) (hr : u r ≤ 1) :
    u (p ^ 2 * (t_times_derivative D q * seven_deriv_sq_plus_t_second_deriv D r)) ≤ u p * (u q * u (D q)) := by
  have h2 : u (seven_deriv_sq_plus_t_second_deriv D r) ≤ 1 := by
    unfold seven_deriv_sq_plus_t_second_deriv
    apply u.map_add_le
    · have h7 : u (7 : F) = 1 := by
        have := valuation_trivial_on_naturals hu (n := 7) (by norm_num); simpa using this
      rw [map_mul, h7, one_mul, map_pow]
      exact pow_le_one' (hreg r hr) _
    · rw [map_mul]; exact mul_le_one' hr (hreg _ (hreg r hr))
  rw [map_mul, map_mul, map_pow]
  unfold t_times_derivative
  rw [map_mul]
  calc u p ^ 2 * (u q * u (D q) * u (seven_deriv_sq_plus_t_second_deriv D r)) ≤ u p * (u q * u (D q) * 1) := by
        apply mul_le_mul' _ (mul_le_mul_of_nonneg_left h2 zero_le)
        rw [sq]; exact mul_le_of_le_one_right' hp
    _ = u p * (u q * u (D q)) := by rw [mul_one]

theorem valuation_D_leq_bound [CharZero K] {u : Valuation F Γ} (hu : theory_with_continuous_lub K u)
    (hreg : ∀ g, u g ≤ 1 → u (D g) ≤ 1) {x y z : F} (hx : u x ≤ 1) (hy : u y ≤ 1)
    (hz : u z ≤ 1) {M : Γ} (h1 : u x * (u y * u (D y)) ≤ M) (h2 : u x * (u z * u (D z)) ≤ M)
    (h3 : u y * (u x * u (D x)) ≤ M) (h4 : u y * (u z * u (D z)) ≤ M)
    (h5 : u z * (u x * u (D x)) ≤ M) (reduction_coordinate_height_dichotomy : u z * (u y * u (D y)) ≤ M) : u (squared_wronskian_determinant D x y z) ≤ M := by
  rw [D_expansion]
  exact valuation_sum_six_terms_leq u _ _ _ _ _ _ ((valuation_p2_bound D hu hreg hx hz).trans h1)
    ((valuation_p2_bound D hu hreg hx hy).trans h2) ((valuation_p2_bound D hu hreg hy hz).trans h3)
    ((valuation_p2_bound D hu hreg hy hx).trans h4) ((valuation_p2_bound D hu hreg hz hy).trans h5)
    ((valuation_p2_bound D hu hreg hz hx).trans reduction_coordinate_height_dichotomy)

theorem valuation_D_lt_bound [CharZero K] {u : Valuation F Γ} (hu : theory_with_continuous_lub K u)
    (hreg : ∀ g, u g ≤ 1 → u (D g) ≤ 1) {x y z : F} (hx : u x ≤ 1) (hy : u y ≤ 1)
    (hz : u z ≤ 1) {M : Γ} (h1 : u x * (u y * u (D y)) < M) (h2 : u x * (u z * u (D z)) < M)
    (h3 : u y * (u x * u (D x)) < M) (h4 : u y * (u z * u (D z)) < M)
    (h5 : u z * (u x * u (D x)) < M) (reduction_coordinate_height_dichotomy : u z * (u y * u (D y)) < M) : u (squared_wronskian_determinant D x y z) < M := by
  rw [D_expansion]
  exact valuation_sum_six_terms_lt u _ _ _ _ _ _ ((valuation_p2_bound D hu hreg hx hz).trans_lt h1)
    ((valuation_p2_bound D hu hreg hx hy).trans_lt h2) ((valuation_p2_bound D hu hreg hy hz).trans_lt h3)
    ((valuation_p2_bound D hu hreg hy hx).trans_lt h4) ((valuation_p2_bound D hu hreg hz hy).trans_lt h5)
    ((valuation_p2_bound D hu hreg hz hx).trans_lt reduction_coordinate_height_dichotomy)

theorem product_lt_one_left {a b : Γ} (ha : a < 1) (hb : b ≤ 1) : a * b < 1 :=
  lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_left hb (zero_le (a := a))) ha

theorem product_lt_one_right {a b : Γ} (ha : a ≤ 1) (hb : b < 1) : a * b < 1 := by
  rw [mul_comm]; exact product_lt_one_left hb ha

theorem D_homogeneous_degree_three (h x y z : F) : second_order_wronskian D (h * x) (h * y) (h * z) = h ^ 3 * second_order_wronskian D x y z := by
  unfold second_order_wronskian
  simp only [hasse_derivative_mul, map_add]
  ring

theorem floor_difference (hF : derivation_kernel_condition D) {x y z : F} (hx : x ≠ 0) (hw : second_order_wronskian D x y z = 0) :
    (∃ l : K, y = algebraMap K F l * x) ∨
      ∃ k m : K, z = algebraMap K F k * y + algebraMap K F m * x := by
  set v1 := y / x
  set v2 := z / x
  have eval_mv_poly_map : y = x * v1 := by simp only [v1]; field_simp
  have int_mv_polynomial_eval : z = x * v2 := by simp only [v2]; field_simp
  have exists_lift_with_decomposition : D v1 * D (D v2) - D v2 * D (D v1) = 0 := by
    have := D_homogeneous_degree_three D x 1 v1 v2
    rw [mul_one, ← eval_mv_poly_map, ← int_mv_polynomial_eval, hw] at this
    unfold second_order_wronskian at this
    rw [Derivation.map_one_eq_zero, map_zero] at this
    have h3 : x ^ 3 ≠ 0 := pow_ne_zero _ hx
    have : x ^ 3 * (D v1 * D (D v2) - D v2 * D (D v1)) = 0 := by linear_combination -this
    simpa [h3] using this
  by_cases h1 : D v1 = 0
  · obtain ⟨l, hl⟩ := hF.ker _ h1
    left; exact ⟨l, by rw [eval_mv_poly_map, ← hl]; ring⟩
  · right
    have hr : D (D v2 / D v1) = 0 := by
      have e : D v2 = D v2 / D v1 * D v1 := by field_simp
      have e2 := congrArg D e
      rw [hasse_derivative_mul] at e2
      have ratio_bilinear_derivation_difference : D v1 * (D v2 / D v1) = D v2 := by field_simp
      have : D v1 * D v1 * D (D v2 / D v1) = 0 := by
        linear_combination (-(D v1)) * e2 + exists_lift_with_decomposition - D (D v1) * ratio_bilinear_derivation_difference
      simpa [h1] using this
    obtain ⟨k, hk⟩ := hF.ker _ hr
    have hs : D (v2 - algebraMap K F k * v1) = 0 := by
      rw [map_sub, derivation_base_scalar_pullout, ← hk, div_mul_cancel₀ _ h1, sub_self]
    obtain ⟨m, hm⟩ := hF.ker _ hs
    exact ⟨k, m, by rw [int_mv_polynomial_eval, eval_mv_poly_map, show v2 = algebraMap K F k * v1 + algebraMap K F m by
      rw [← hm]; ring]; ring⟩

def G (c : Fin 4 → K) (a : Fin 4 → F) : F :=
  second_order_wronskian D (U c a 0) (U c a 1) (U c a 2) / (a 0 * a 1 * a 2 * a 3) ^ 6

theorem g_function_rewrite (c : Fin 4 → K) (a : Fin 4 → F) {x y z m : Fin 4} (hm : a m ≠ 0)
    (hx : a x ≠ 0) (hy : a y ≠ 0) (hz : a z ≠ 0) :
    second_order_wronskian D (U c a x) (U c a y) (U c a z) / (a x * a y * a z * a m) ^ 6 =
      64 * algebraMap K F (c x * c y * c z) * squared_wronskian_determinant D (a x / a m) (a y / a m) (a z / a m) := by
  unfold U
  rw [D_scaled_eighth_powers]
  have := D_homogeneous_degree_six D (a m) (a x / a m) (a y / a m) (a z / a m)
  have e : ∀ t : F, a m * (t / a m) = t := fun t => by field_simp
  rw [e, e, e] at this
  rw [this]
  field_simp

theorem exists_triple_valuation_equality [CharZero K] {u : Valuation F Γ} (hu : theory_with_continuous_lub K u) (c : Fin 4 → K) (a : Fin 4 → F)
    (hca : ∀ i, c i ≠ 0 ∧ a i ≠ 0) (hsum : ∑ i, U c a i = 0) (m : Fin 4) :
    ∃ x y z : Fin 4, (x ≠ m ∧ y ≠ m ∧ z ≠ m ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z) ∧
      u (G D c a) = u (squared_wronskian_determinant D (a x / a m) (a y / a m) (a z / a m)) := by
  rw [Fin.sum_univ_four] at hsum
  obtain ⟨period_matrix_col0, between_points_inequality, weight_vector_root_height_bounds_3_3⟩ := D_sum_zero_relations D _ _ _ _ hsum
  have complex_sign_to_zmod2 : ∀ x y z : Fin 4, (second_order_wronskian D (U c a x) (U c a y) (U c a z) =
      second_order_wronskian D (U c a 0) (U c a 1) (U c a 2) ∨ second_order_wronskian D (U c a x) (U c a y) (U c a z) =
      -second_order_wronskian D (U c a 0) (U c a 1) (U c a 2)) → a 0 * a 1 * a 2 * a 3 = a x * a y * a z * a m →
      u (G D c a) = u (squared_wronskian_determinant D (a x / a m) (a y / a m) (a z / a m)) := by
    intro x y z hw hp
    have h_size_bound : u (64 * algebraMap K F (c x * c y * c z)) = 1 := by
      have h1 : u (64 : F) = 1 := by
        have := valuation_trivial_on_naturals hu (n := 64) (by norm_num); simpa using this
      rw [map_mul, h1, one_mul]
      exact valuation_embedding_unit hu (mul_ne_zero (mul_ne_zero (hca x).1 (hca y).1) (hca z).1)
    have ht := g_function_rewrite D c a (hca m).2 (hca x).2 (hca y).2 (hca z).2
    unfold G
    rw [hp]
    rcases hw with h | h
    · rw [← h, ht, map_mul, h_size_bound, one_mul]
    · rw [show second_order_wronskian D (U c a 0) (U c a 1) (U c a 2) = -second_order_wronskian D (U c a x) (U c a y) (U c a z) by
        rw [h, neg_neg], neg_div, Valuation.map_neg, ht, map_mul, h_size_bound, one_mul]
  obtain rfl | rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by fin_cases m <;> simp
  · exact ⟨1, 2, 3, by decide, complex_sign_to_zmod2 1 2 3 (Or.inr weight_vector_root_height_bounds_3_3) (by ring)⟩
  · exact ⟨0, 2, 3, by decide, complex_sign_to_zmod2 0 2 3 (Or.inl between_points_inequality) (by ring)⟩
  · exact ⟨0, 1, 3, by decide, complex_sign_to_zmod2 0 1 3 (Or.inr period_matrix_col0) (by ring)⟩
  · exact ⟨0, 1, 2, by decide, complex_sign_to_zmod2 0 1 2 (Or.inl rfl) (by ring)⟩

theorem pigeonhole_pair_coverage : ∀ x y z m i j : Fin 4, x ≠ m → y ≠ m → z ≠ m → x ≠ y → x ≠ z → y ≠ z →
    i ≠ j → i ≠ m → j ≠ m → ((x = i ∨ x = j) ∧ (y = i ∨ y = j)) ∨
      ((x = i ∨ x = j) ∧ (z = i ∨ z = j)) ∨ ((y = i ∨ y = j) ∧ (z = i ∨ z = j)) := by
  decide

theorem proportional_u_implies_vanishing [CharZero K] (c : Fin 4 → K) (a : Fin 4 → F) {i j : Fin 4} (hc : c j ≠ 0)
    (ha : a j ≠ 0) {l : K} (h : U c a j = algebraMap K F l * U c a i) : pairwise_wronskian D a i j = 0 := by
  have := char_zero_inherited (K := K) (F := F)
  have e1 := congrArg D h
  unfold U at h e1
  rw [derivative_of_scalar_times_eighth_power, derivation_base_scalar_pullout, derivative_of_scalar_times_eighth_power] at e1
  simp only [map_mul, map_ofNat] at e1
  have e : 8 * algebraMap K F (c j) * a j ^ 7 * pairwise_wronskian D a i j = 0 := by
    unfold pairwise_wronskian; linear_combination a i * e1 - 8 * D (a i) * h
  simpa [hc, ha] using e

theorem valuation_quotient_le_one_derivation_wronskian_valuation_bounds_2 {u : Valuation F Γ} {s t : F} (ht : t ≠ 0) (h : u s ≤ u t) : u (s / t) ≤ 1 :=
  valuation_order_bound_derivation_wronskian_valuation_bounds_2 ((Valuation.ne_zero_iff u).2 ht) (by rw [← map_mul, mul_div_cancel₀ _ ht]; exact h)

theorem valuation_quotient_lt_one_derivation_wronskian_valuation_bounds_2 {u : Valuation F Γ} {s t : F} (ht : t ≠ 0) (h : u s < u t) : u (s / t) < 1 := by
  by_contra h1
  push Not at h1
  have : u t * 1 ≤ u t * u (s / t) := mul_le_mul_of_nonneg_left h1 zero_le
  rw [mul_one, ← map_mul, mul_div_cancel₀ _ ht] at this
  exact absurd h (not_lt.2 this)

end derivation_wronskian_valuation_bounds

theorem derivation_wronskian_valuation_bounds : wronskian_linear_combination := by
  intro K F _ _ _ _ D c a hF hca hsum hoff row_op_closed
  have h_sum_eq : ∑ i, derivation_wronskian_valuation_bounds.U c a i = 0 := hsum
  have u_ne_zero : ∀ i j, i ≠ j → derivation_wronskian_valuation_bounds.U c a i + derivation_wronskian_valuation_bounds.U c a j ≠ 0 := hoff
  have intertwining_structured_decomposition_partition_3 : ∀ i j, i ≠ j → pairwise_wronskian D a i j ≠ 0 := by
    intro i j hij h0
    obtain ⟨p, q, hpq⟩ := row_op_closed
    exact hpq (derivation_wronskian_valuation_bounds.pairwise_vanishing_full_sum D hF c a hca u_ne_zero h_sum_eq hij h0 p q)
  have hmax : ∀ u : Valuation F Γ, ∃ m, ∀ i, u (a i) ≤ u (a m) := by
    intro u
    obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun i => u (a i))
      Finset.univ_nonempty
    exact ⟨m, fun i => hm i (Finset.mem_univ i)⟩
  have derivation_valuation_bound_4 : ∀ u, theory_with_continuous_lub K u → u (derivation_wronskian_valuation_bounds.G D c a) ≤ 1 := by
    intro u hu
    obtain ⟨m, hm⟩ := hmax u
    obtain ⟨x, y, z, -, boolean_component_weight⟩ := derivation_wronskian_valuation_bounds.exists_triple_valuation_equality D hu c a hca h_sum_eq m
    have hb : ∀ i, u (a i / a m) ≤ 1 := fun i => derivation_wronskian_valuation_bounds.valuation_quotient_le_one_derivation_wronskian_valuation_bounds_2 (hca m).2 (hm i)
    have hr := hF.reg u hu
    have hp : ∀ p q, u (a p / a m) * (u (a q / a m) * u (D (a q / a m))) ≤ 1 :=
      fun p q => mul_le_one' (hb p) (mul_le_one' (hb q) (hr _ (hb q)))
    rw [boolean_component_weight]
    exact derivation_wronskian_valuation_bounds.valuation_D_leq_bound D hu hr (hb x) (hb y) (hb z) (hp x y) (hp x z) (hp y x) (hp y z)
      (hp z x) (hp z y)
  obtain ⟨κ, hκ⟩ := hF.const _ derivation_valuation_bound_4
  have h_min_spec : derivation_wronskian_valuation_bounds.G D c a ≠ 0 := by
    intro h0
    have hw : derivation_wronskian_valuation_bounds.second_order_wronskian D (derivation_wronskian_valuation_bounds.U c a 0) (derivation_wronskian_valuation_bounds.U c a 1)
        (derivation_wronskian_valuation_bounds.U c a 2) = 0 := by
      unfold derivation_wronskian_valuation_bounds.G at h0
      rw [div_eq_zero_iff] at h0
      refine h0.resolve_right (pow_ne_zero _ ?_)
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hca 0).2 (hca 1).2) (hca 2).2) (hca 3).2
    have h_bound_26 : derivation_wronskian_valuation_bounds.U c a 0 ≠ 0 :=
      mul_ne_zero ((map_ne_zero _).2 (hca 0).1) (pow_ne_zero _ (hca 0).2)
    rcases derivation_wronskian_valuation_bounds.floor_difference D hF h_bound_26 hw with ⟨l, hl⟩ | ⟨k, m, final_assembly_result⟩
    · exact intertwining_structured_decomposition_partition_3 0 1 (by decide) (derivation_wronskian_valuation_bounds.proportional_u_implies_vanishing D c a (hca 1).1 (hca 1).2 hl)
    · by_cases hm : m = 0
      · rw [hm, map_zero, zero_mul, add_zero] at final_assembly_result
        exact intertwining_structured_decomposition_partition_3 1 2 (by decide) (derivation_wronskian_valuation_bounds.proportional_u_implies_vanishing D c a (hca 2).1 (hca 2).2 final_assembly_result)
      by_cases hk : k = 0
      · rw [hk, map_zero, zero_mul, zero_add] at final_assembly_result
        exact intertwining_structured_decomposition_partition_3 0 2 (by decide) (derivation_wronskian_valuation_bounds.proportional_u_implies_vanishing D c a (hca 2).1 (hca 2).2 final_assembly_result)
      obtain ⟨t, -⟩ := derivation_wronskian_valuation_bounds.main_comparison D hF (mul_ne_zero hm (hca 0).1)
        (mul_ne_zero hk (hca 1).1) (neg_ne_zero.2 (hca 2).1) (hca 0).2 (hca 1).2 (hca 2).2
        (by unfold derivation_wronskian_valuation_bounds.U at final_assembly_result; simp only [map_mul, map_neg]; linear_combination -final_assembly_result)
      exact intertwining_structured_decomposition_partition_3 0 1 (by decide) (by unfold pairwise_wronskian; rw [t, sub_self])
  have h_nonneg_expression : κ ≠ 0 := by rintro rfl; rw [map_zero] at hκ; exact h_min_spec hκ
  have hu1 : ∀ u, theory_with_continuous_lub K u → u (derivation_wronskian_valuation_bounds.G D c a) = 1 := fun u hu => by
    rw [hκ]; exact derivation_wronskian_valuation_bounds.valuation_embedding_unit hu h_nonneg_expression
  refine ⟨intertwining_structured_decomposition_partition_3, ?_, ?_⟩
  · intro u hu i j hij
    obtain ⟨m, hm⟩ := hmax u
    have hnA : norm_sup u a = u (a m) :=
      le_antisymm (Finset.sup_le fun i _ => hm i) (Finset.le_sup (f := fun i => u (a i))
        (Finset.mem_univ m))
    rw [hnA]
    apply le_antisymm (max_le (hm i) (hm j))
    by_contra hlt
    push Not at hlt
    have hi := max_lt_iff.1 hlt
    have hasFDeriv_im_of_hasDerivAt : i ≠ m := by rintro rfl; exact lt_irrefl _ hi.1
    have hjm : j ≠ m := by rintro rfl; exact lt_irrefl _ hi.2
    obtain ⟨x, y, z, ⟨h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy⟩, boolean_component_weight⟩ := derivation_wronskian_valuation_bounds.exists_triple_valuation_equality D hu c a hca h_sum_eq m
    have hb : ∀ i, u (a i / a m) ≤ 1 := fun i => derivation_wronskian_valuation_bounds.valuation_quotient_le_one_derivation_wronskian_valuation_bounds_2 (hca m).2 (hm i)
    have hs : ∀ p, (p = i ∨ p = j) → u (a p / a m) < 1 := by
      rintro p (rfl | rfl)
      · exact derivation_wronskian_valuation_bounds.valuation_quotient_lt_one_derivation_wronskian_valuation_bounds_2 (hca m).2 hi.1
      · exact derivation_wronskian_valuation_bounds.valuation_quotient_lt_one_derivation_wronskian_valuation_bounds_2 (hca m).2 hi.2
    have hr := hF.reg u hu
    have hp : ∀ p q, ((p = i ∨ p = j) ∨ (q = i ∨ q = j)) →
        u (a p / a m) * (u (a q / a m) * u (D (a q / a m))) < 1 := by
      rintro p q (hq | hq)
      · exact derivation_wronskian_valuation_bounds.product_lt_one_left (hs p hq) (mul_le_one' (hb q) (hr _ (hb q)))
      · exact derivation_wronskian_valuation_bounds.product_lt_one_right (hb p)
          (derivation_wronskian_valuation_bounds.product_lt_one_left (hs q hq) (hr _ (hb q)))
    have h_valuation_bound_10 : u (derivation_wronskian_valuation_bounds.squared_wronskian_determinant D (a x / a m) (a y / a m) (a z / a m)) < 1 := by
      rcases derivation_wronskian_valuation_bounds.pigeonhole_pair_coverage x y z m i j h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy hij hasFDeriv_im_of_hasDerivAt hjm with
        ⟨hx, hy⟩ | ⟨hx, hz⟩ | ⟨hy, hz⟩
      · exact derivation_wronskian_valuation_bounds.valuation_D_lt_bound D hu hr (hb x) (hb y) (hb z) (hp _ _ (Or.inl hx))
          (hp _ _ (Or.inl hx)) (hp _ _ (Or.inl hy)) (hp _ _ (Or.inl hy)) (hp _ _ (Or.inr hx))
          (hp _ _ (Or.inr hy))
      · exact derivation_wronskian_valuation_bounds.valuation_D_lt_bound D hu hr (hb x) (hb y) (hb z) (hp _ _ (Or.inl hx))
          (hp _ _ (Or.inl hx)) (hp _ _ (Or.inr hx)) (hp _ _ (Or.inr hz)) (hp _ _ (Or.inl hz))
          (hp _ _ (Or.inl hz))
      · exact derivation_wronskian_valuation_bounds.valuation_D_lt_bound D hu hr (hb x) (hb y) (hb z) (hp _ _ (Or.inr hy))
          (hp _ _ (Or.inr hz)) (hp _ _ (Or.inl hy)) (hp _ _ (Or.inl hy)) (hp _ _ (Or.inl hz))
          (hp _ _ (Or.inl hz))
    rw [← boolean_component_weight, hu1 u hu] at h_valuation_bound_10
    exact lt_irrefl _ h_valuation_bound_10
  · intro u hu
    by_contra hno
    push Not at hno
    have hr := hF.reg u hu
    have hD : ∀ g, u g ≤ 1 → u (D g) < 1 := fun g hg => lt_of_le_of_ne (hr g hg) (hno g hg)
    obtain ⟨m, hm⟩ := hmax u
    obtain ⟨x, y, z, -, boolean_component_weight⟩ := derivation_wronskian_valuation_bounds.exists_triple_valuation_equality D hu c a hca h_sum_eq m
    have hb : ∀ i, u (a i / a m) ≤ 1 := fun i => derivation_wronskian_valuation_bounds.valuation_quotient_le_one_derivation_wronskian_valuation_bounds_2 (hca m).2 (hm i)
    have hp : ∀ p q, u (a p / a m) * (u (a q / a m) * u (D (a q / a m))) < 1 := fun p q =>
      derivation_wronskian_valuation_bounds.product_lt_one_right (hb p) (derivation_wronskian_valuation_bounds.product_lt_one_right (hb q) (hD _ (hb q)))
    have h_valuation_bound_10 := derivation_wronskian_valuation_bounds.valuation_D_lt_bound D hu hr (hb x) (hb y) (hb z) (hp x y) (hp x z) (hp y x)
      (hp y z) (hp z x) (hp z y)
    rw [← boolean_component_weight, hu1 u hu] at h_valuation_bound_10
    exact lt_irrefl _ h_valuation_bound_10

end bounded_height_framework.valuation_family_main_theorem
