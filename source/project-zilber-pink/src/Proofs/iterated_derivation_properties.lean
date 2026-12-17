import Proofs.witt_vector_weight_bounds_2

noncomputable section

namespace bounded_height_framework.D

namespace proj_properties

variable {K B : Type} [Field K] [CommRing B] [Algebra K B] (modified_derivative_sequence : Derivation K B B)

theorem derivation_product_rule_iterated_derivation_properties_2 (a b : B) : modified_derivative_sequence (a * b) = a * modified_derivative_sequence b + b * modified_derivative_sequence a := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

theorem iterated_derivation_base_case (g u : B) : linear_map_lift modified_derivative_sequence g u 1 = modified_derivative_sequence u := rfl

theorem iterated_derivation_recurrence_iterated_derivation_properties_2 (g u : B) (j : ℕ) :
    linear_map_lift modified_derivative_sequence g u (j + 2) =
      g * modified_derivative_sequence (linear_map_lift modified_derivative_sequence g u (j + 1)) - ((2 * j + 1 : ℕ) : B) * (modified_derivative_sequence g * linear_map_lift modified_derivative_sequence g u (j + 1)) := rfl

theorem iterated_derivation_recurrence_variant (g u : B) (j : ℕ) :
    linear_map_lift modified_derivative_sequence g u (j + 1 + 1) =
      g * modified_derivative_sequence (linear_map_lift modified_derivative_sequence g u (j + 1)) - ((2 * j + 1 : ℕ) : B) * (modified_derivative_sequence g * linear_map_lift modified_derivative_sequence g u (j + 1)) := rfl

theorem iterated_derivation_scalar_pullout {c : B} (hc : modified_derivative_sequence c = 0) (g u : B) (j : ℕ) :
    linear_map_lift modified_derivative_sequence g (c * u) j = c * linear_map_lift modified_derivative_sequence g u j := by
  have key : ∀ j, linear_map_lift modified_derivative_sequence g (c * u) j = c * linear_map_lift modified_derivative_sequence g u j ∧
      linear_map_lift modified_derivative_sequence g (c * u) (j + 1) = c * linear_map_lift modified_derivative_sequence g u (j + 1) := by
    intro j
    induction j with
    | zero => exact ⟨rfl, by rw [zero_add, iterated_derivation_base_case, iterated_derivation_base_case, derivation_product_rule_iterated_derivation_properties_2, hc, mul_zero, add_zero]⟩
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      rw [iterated_derivation_recurrence_variant, iterated_derivation_recurrence_variant, ih.2, derivation_product_rule_iterated_derivation_properties_2, hc]
      ring
  exact (key j).1

theorem iterated_derivation_additive_iterated_derivation_properties_2 (g u v : B) (j : ℕ) : linear_map_lift modified_derivative_sequence g (u + v) j = linear_map_lift modified_derivative_sequence g u j + linear_map_lift modified_derivative_sequence g v j := by
  have key : ∀ j, linear_map_lift modified_derivative_sequence g (u + v) j = linear_map_lift modified_derivative_sequence g u j + linear_map_lift modified_derivative_sequence g v j ∧
      linear_map_lift modified_derivative_sequence g (u + v) (j + 1) = linear_map_lift modified_derivative_sequence g u (j + 1) + linear_map_lift modified_derivative_sequence g v (j + 1) := by
    intro j
    induction j with
    | zero => exact ⟨rfl, by rw [zero_add, iterated_derivation_base_case, iterated_derivation_base_case, iterated_derivation_base_case, map_add]⟩
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      rw [iterated_derivation_recurrence_variant modified_derivative_sequence g (u + v), iterated_derivation_recurrence_variant modified_derivative_sequence g u, iterated_derivation_recurrence_variant modified_derivative_sequence g v, ih.2, map_add]
      ring
  exact (key j).1

theorem proj_scalar_pullout (p : ℕ) (g w_is_grade_zero : B) {c : B} (hc : modified_derivative_sequence c = 0) (u : B) :
    proj p modified_derivative_sequence g w_is_grade_zero (c * u) = c * proj p modified_derivative_sequence g w_is_grade_zero u := by
  simp only [proj, iterated_derivation_scalar_pullout modified_derivative_sequence hc, mul_add, Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun j _ => by ring

theorem proj_additive (p : ℕ) (g w_is_grade_zero u v : B) :
    proj p modified_derivative_sequence g w_is_grade_zero (u + v) = proj p modified_derivative_sequence g w_is_grade_zero u + proj p modified_derivative_sequence g w_is_grade_zero v := by
  simp only [proj, iterated_derivation_additive_iterated_derivation_properties_2, mul_add, Finset.sum_add_distrib]
  ring

theorem proj_mod_h (p : ℕ) (g w_is_grade_zero u : B) :
    proj p modified_derivative_sequence g w_is_grade_zero u - g ^ (2 * p) * u ∈ Ideal.span {w_is_grade_zero} := by
  rw [proj, add_sub_cancel_left]
  refine Ideal.sum_mem _ fun j hj => Ideal.mem_span_singleton.mpr ?_
  have hj1 : j ≠ 0 := by have := (Finset.mem_Ico.mp hj).1; omega
  exact (((dvd_pow (dvd_neg.mpr dvd_rfl) hj1).mul_right _).mul_right _).mul_right _

theorem derivation_ideal_power_reduction_iterated_derivation_properties_2 {w_is_grade_zero x : B} (n : ℕ) (hx : x ∈ Ideal.span {w_is_grade_zero ^ n}) :
    modified_derivative_sequence x ∈ Ideal.span {w_is_grade_zero ^ (n - 1)} := by
  obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  rw [derivation_product_rule_iterated_derivation_properties_2, Derivation.leibniz_pow]
  refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ ?_) (Ideal.mul_mem_right _ _ ?_)
  · rw [smul_eq_mul, nsmul_eq_mul]
    exact Ideal.mem_span_singleton.mpr ⟨(n : B) * modified_derivative_sequence w_is_grade_zero, by ring⟩
  · exact Ideal.mem_span_singleton.mpr (pow_dvd_pow w_is_grade_zero (Nat.sub_le n 1))

theorem iterated_derivation_mul_h_base (g w_is_grade_zero E : B) (hw0 : modified_derivative_sequence w_is_grade_zero = g) :
    linear_map_lift modified_derivative_sequence g (w_is_grade_zero * E) 1 = w_is_grade_zero * linear_map_lift modified_derivative_sequence g E 1 + g * E := by
  rw [iterated_derivation_base_case, iterated_derivation_base_case, derivation_product_rule_iterated_derivation_properties_2, hw0]
  ring

theorem iterated_derivation_mul_h_recurrence (g w_is_grade_zero E : B) (hw0 : modified_derivative_sequence w_is_grade_zero = g) (i : ℕ) :
    linear_map_lift modified_derivative_sequence g (w_is_grade_zero * E) (i + 2) =
      w_is_grade_zero * linear_map_lift modified_derivative_sequence g E (i + 2) + ((i + 2 : ℕ) : B) * (g * g) * linear_map_lift modified_derivative_sequence g E (i + 1) := by
  induction i with
  | zero =>
    rw [iterated_derivation_recurrence_iterated_derivation_properties_2 modified_derivative_sequence g (w_is_grade_zero * E) 0, iterated_derivation_recurrence_iterated_derivation_properties_2 modified_derivative_sequence g E 0]
    simp only [zero_add, iterated_derivation_mul_h_base modified_derivative_sequence g w_is_grade_zero E hw0, iterated_derivation_base_case, map_add, derivation_product_rule_iterated_derivation_properties_2, hw0]
    push_cast
    ring
  | succ i ih =>
    have hY := iterated_derivation_recurrence_iterated_derivation_properties_2 modified_derivative_sequence g E i
    rw [iterated_derivation_recurrence_iterated_derivation_properties_2 modified_derivative_sequence g (w_is_grade_zero * E) (i + 1), iterated_derivation_recurrence_iterated_derivation_properties_2 modified_derivative_sequence g E (i + 1), show i + 1 + 1 = i + 2 from rfl, ih]
    simp only [map_add, derivation_product_rule_iterated_derivation_properties_2, hw0, Derivation.map_natCast]
    push_cast at hY ⊢
    linear_combination (-((i : B) + 2) * (g * g)) * hY

theorem iterated_derivation_c_mul_E_ideal_bound (p : ℕ) (g w_is_grade_zero w_of_EE_identity E : B) (hw1 : modified_derivative_sequence w_of_EE_identity = -(w_is_grade_zero ^ (p - 1) * g)) (j : ℕ) :
    linear_map_lift modified_derivative_sequence g (w_of_EE_identity * E) j - w_of_EE_identity * linear_map_lift modified_derivative_sequence g E j ∈ Ideal.span {w_is_grade_zero ^ (p - j)} := by
  have key : ∀ j, (linear_map_lift modified_derivative_sequence g (w_of_EE_identity * E) j - w_of_EE_identity * linear_map_lift modified_derivative_sequence g E j ∈ Ideal.span {w_is_grade_zero ^ (p - j)}) ∧
      (linear_map_lift modified_derivative_sequence g (w_of_EE_identity * E) (j + 1) - w_of_EE_identity * linear_map_lift modified_derivative_sequence g E (j + 1) ∈ Ideal.span {w_is_grade_zero ^ (p - (j + 1))}) := by
    intro j
    induction j with
    | zero =>
      refine ⟨?_, ?_⟩
      · show w_of_EE_identity * E - w_of_EE_identity * E ∈ _
        rw [sub_self]
        exact Ideal.zero_mem _
      · rw [zero_add, iterated_derivation_base_case, iterated_derivation_base_case, derivation_product_rule_iterated_derivation_properties_2, hw1, add_sub_cancel_left]
        exact Ideal.mem_span_singleton.mpr ⟨-(E * g), by ring⟩
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      have hD := derivation_ideal_power_reduction_iterated_derivation_properties_2 modified_derivative_sequence _ ih.2
      rw [Nat.sub_sub] at hD
      have heq : linear_map_lift modified_derivative_sequence g (w_of_EE_identity * E) (j + 1 + 1) - w_of_EE_identity * linear_map_lift modified_derivative_sequence g E (j + 1 + 1) =
          g * modified_derivative_sequence (linear_map_lift modified_derivative_sequence g (w_of_EE_identity * E) (j + 1) - w_of_EE_identity * linear_map_lift modified_derivative_sequence g E (j + 1)) +
            g * (linear_map_lift modified_derivative_sequence g E (j + 1) * modified_derivative_sequence w_of_EE_identity) -
            ((2 * j + 1 : ℕ) : B) * modified_derivative_sequence g * (linear_map_lift modified_derivative_sequence g (w_of_EE_identity * E) (j + 1) - w_of_EE_identity * linear_map_lift modified_derivative_sequence g E (j + 1)) := by
        rw [iterated_derivation_recurrence_variant modified_derivative_sequence g (w_of_EE_identity * E) j, iterated_derivation_recurrence_variant modified_derivative_sequence g E j, map_sub, derivation_product_rule_iterated_derivation_properties_2 modified_derivative_sequence w_of_EE_identity]
        ring
      rw [heq]
      refine Ideal.sub_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ hD)
        (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ ?_)))
        (Ideal.mul_mem_left _ _
          (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow w_is_grade_zero (by omega)) ih.2))
      rw [hw1]
      exact neg_mem (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton.mpr (pow_dvd_pow w_is_grade_zero (by omega))))
  exact (key j).1

theorem divided_power_expansion_identity (p : ℕ) [CharP K p] (g w_is_grade_zero v E : B) (hw0 : modified_derivative_sequence w_is_grade_zero = g)
    (boolean_component_weight : v = -w_is_grade_zero) (n : ℕ) (hn : n + 2 ≤ p) :
    g ^ (2 * p) * (w_is_grade_zero * E) + ∑ j ∈ Finset.Ico 1 (n + 2),
        v ^ j * algebraMap K B ((j.factorial : K)⁻¹) * g ^ (2 * p + 1 - 2 * j) * linear_map_lift modified_derivative_sequence g (w_is_grade_zero * E) j =
      v ^ (n + 1) * w_is_grade_zero * algebraMap K B (((n + 1).factorial : K)⁻¹) * g ^ (2 * p + 1 - 2 * (n + 1)) *
        linear_map_lift modified_derivative_sequence g E (n + 1) := by
  induction n with
  | zero =>
    simp only [zero_add]
    rw [show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton, iterated_derivation_mul_h_base modified_derivative_sequence g w_is_grade_zero E hw0]
    have hA : algebraMap K B (((Nat.factorial 1 : ℕ) : K)⁻¹) = 1 := by simp
    have hg : g ^ (2 * p) = g ^ (2 * p + 1 - 2 * 1) * g := by
      rw [← pow_succ]
      congr 1
      omega
    linear_combination (w_is_grade_zero * E) * hg + (v * g ^ (2 * p + 1 - 2 * 1) * g * E) * hA +
      (g ^ (2 * p + 1 - 2 * 1) * g * E) * boolean_component_weight
  | succ n ih =>
    rw [show n + 1 + 2 = n + 2 + 1 by omega, Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 2), ← add_assoc,
      ih (by omega), show n + 1 + 1 = n + 2 from rfl, iterated_derivation_mul_h_recurrence modified_derivative_sequence g w_is_grade_zero E hw0 n]
    have hn2 : ((n + 2 : ℕ) : K) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff K p]
      intro hd
      have := Nat.le_of_dvd (by omega) hd
      omega
    have hfac : (n + 2).factorial = (n + 2) * (n + 1).factorial := Nat.factorial_succ (n + 1)
    have ha : algebraMap K B (((n + 2).factorial : K)⁻¹) * ((n + 2 : ℕ) : B) =
        algebraMap K B (((n + 1).factorial : K)⁻¹) := by
      rw [← map_natCast (algebraMap K B) (n + 2), ← map_mul]
      congr 1
      rw [hfac, Nat.cast_mul, mul_inv, mul_right_comm, inv_mul_cancel₀ hn2, one_mul]
    have hg1 : g ^ (2 * p + 1 - 2 * (n + 1)) = g ^ (2 * p + 1 - 2 * (n + 2)) * (g * g) := by
      rw [← sq, ← pow_add]
      congr 1
      omega
    linear_combination (v ^ (n + 2) * g ^ (2 * p + 1 - 2 * (n + 2)) * (g * g) * linear_map_lift modified_derivative_sequence g E (n + 1)) * ha -
      (v ^ (n + 1) * v * algebraMap K B (((n + 1).factorial : K)⁻¹) * linear_map_lift modified_derivative_sequence g E (n + 1)) * hg1 +
      (v ^ (n + 1) * algebraMap K B (((n + 1).factorial : K)⁻¹) * linear_map_lift modified_derivative_sequence g E (n + 1) *
        g ^ (2 * p + 1 - 2 * (n + 1))) * boolean_component_weight

theorem proj_in_span_w_pow_p (p : ℕ) [hp : Fact p.Prime] [CharP K p] (g w_is_grade_zero E : B) (hw0 : modified_derivative_sequence w_is_grade_zero = g) :
    proj p modified_derivative_sequence g w_is_grade_zero (w_is_grade_zero * E) ∈ Ideal.span {w_is_grade_zero ^ p} := by
  have h2 := hp.out.two_le
  have key := divided_power_expansion_identity modified_derivative_sequence p g w_is_grade_zero (-w_is_grade_zero) E hw0 rfl (p - 2) (by omega)
  rw [show p - 2 + 2 = p by omega] at key
  rw [proj, key, neg_pow]
  refine Ideal.mem_span_singleton.mpr ⟨(-1) ^ (p - 2 + 1) * algebraMap K B (((p - 2 + 1).factorial : K)⁻¹) *
    g ^ (2 * p + 1 - 2 * (p - 2 + 1)) * linear_map_lift modified_derivative_sequence g E (p - 2 + 1), ?_⟩
  have hw : w_is_grade_zero ^ p = w_is_grade_zero ^ (p - 2 + 1) * w_is_grade_zero := by
    rw [← pow_succ]
    congr 1
    omega
  rw [hw]
  ring

theorem proj_in_span_w_pow_p_and_v (p : ℕ) (g w_is_grade_zero w_of_EE_identity E : B) (hw1 : modified_derivative_sequence w_of_EE_identity = -(w_is_grade_zero ^ (p - 1) * g)) :
    proj p modified_derivative_sequence g w_is_grade_zero (w_of_EE_identity * E) ∈ Ideal.span {w_is_grade_zero ^ p, w_of_EE_identity} := by
  have h1 : w_of_EE_identity ∈ Ideal.span ({w_is_grade_zero ^ p, w_of_EE_identity} : Set B) := Ideal.subset_span (by simp)
  have h0 : w_is_grade_zero ^ p ∈ Ideal.span ({w_is_grade_zero ^ p, w_of_EE_identity} : Set B) := Ideal.subset_span (by simp)
  rw [proj]
  refine Ideal.add_mem _ ?_ (Ideal.sum_mem _ fun j hj => ?_)
  · rw [mul_comm w_of_EE_identity E, ← mul_assoc]
    exact Ideal.mul_mem_left _ _ h1
  · have h_nonneg : j ≤ p := (Finset.mem_Ico.mp hj).2.le
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp (iterated_derivation_c_mul_E_ideal_bound modified_derivative_sequence p g w_is_grade_zero w_of_EE_identity E hw1 j)
    have hX : linear_map_lift modified_derivative_sequence g (w_of_EE_identity * E) j = linear_map_lift modified_derivative_sequence g E j * w_of_EE_identity + z * w_is_grade_zero ^ (p - j) := by
      rw [hz]
      ring
    have house_pow_le_pow_house : w_is_grade_zero ^ p = w_is_grade_zero ^ j * w_is_grade_zero ^ (p - j) := by rw [← pow_add, Nat.add_sub_cancel' h_nonneg]
    rw [hX, neg_pow]
    have hsplit : (-1) ^ j * w_is_grade_zero ^ j * algebraMap K B ((j.factorial : K)⁻¹) * g ^ (2 * p + 1 - 2 * j) *
        (linear_map_lift modified_derivative_sequence g E j * w_of_EE_identity + z * w_is_grade_zero ^ (p - j)) =
        ((-1) ^ j * w_is_grade_zero ^ j * algebraMap K B ((j.factorial : K)⁻¹) * g ^ (2 * p + 1 - 2 * j) * linear_map_lift modified_derivative_sequence g E j) * w_of_EE_identity +
        ((-1) ^ j * algebraMap K B ((j.factorial : K)⁻¹) * g ^ (2 * p + 1 - 2 * j) * z) * w_is_grade_zero ^ p := by
      rw [house_pow_le_pow_house]
      ring
    rw [hsplit]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_left _ _ h0)

end proj_properties

theorem projection_map_properties : proj_properties := by
  unfold proj_properties
  intro p _ K _ _ B _ _ _ modified_derivative_sequence g w_is_grade_zero w_of_EE_identity _ hw0 hw1
  refine ⟨fun c u hc => proj_properties.proj_scalar_pullout modified_derivative_sequence p g w_is_grade_zero hc u, fun u v => proj_properties.proj_additive modified_derivative_sequence p g w_is_grade_zero u v,
    fun u => proj_properties.proj_mod_h modified_derivative_sequence p g w_is_grade_zero u, fun E => ⟨?_, proj_properties.proj_in_span_w_pow_p_and_v modified_derivative_sequence p g w_is_grade_zero w_of_EE_identity E hw1⟩⟩
  exact Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
    (proj_properties.proj_in_span_w_pow_p modified_derivative_sequence p g w_is_grade_zero E hw0)

end bounded_height_framework.D
