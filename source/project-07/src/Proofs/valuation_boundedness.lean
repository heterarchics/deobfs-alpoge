module
public import Proofs.wronskian_bracket_expansion

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler.weight_and_valuation_bounds
open NumberField Module Polynomial IntermediateField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds valuation_height_bounds_4.matrix_filtration_data Finset

section Bounds
variable {F : Type} [Field F] (w : AbsoluteValue F ℝ)

theorem monotone_in_N_B {N N' : ℕ} {x : F} {B B' : ℝ} (h : absolute_value_bound_heights_valuations_kahler w N x B) (hN : N ≤ N')
    (hB : B ≤ B') (h0 : 0 ≤ B) : absolute_value_bound_heights_valuations_kahler w N' x B' :=
  ⟨h.1.trans (mul_le_mul (by exact_mod_cast hN) hB h0 (Nat.cast_nonneg _)),
    fun hw => (h.2 hw).trans hB⟩

theorem weight_bound_implies_bounded_at_one {x : F} {B : ℝ} (h : w x ≤ B) : absolute_value_bound_heights_valuations_kahler w 1 x B :=
  ⟨by simpa using h, fun _ => h⟩

theorem unit_weight_bound {N : ℕ} {x : F} {B : ℝ} (h : w x ≤ 1) (hN : 1 ≤ N) (hB : 1 ≤ B) :
    absolute_value_bound_heights_valuations_kahler w N x B :=
  monotone_in_N_B w (weight_bound_implies_bounded_at_one w h) hN hB zero_le_one

theorem bounded_product_weight_and_valuation_bounds {N N' : ℕ} {x y : F} {B B' : ℝ} (hx : absolute_value_bound_heights_valuations_kahler w N x B)
    (hy : absolute_value_bound_heights_valuations_kahler w N' y B') : absolute_value_bound_heights_valuations_kahler w (N * N') (x * y) (B * B') := by
  refine ⟨?_, fun hw => ?_⟩
  · rw [map_mul]
    calc w x * w y ≤ (N * B) * (N' * B') :=
          mul_le_mul hx.1 hy.1 (w.nonneg _) ((w.nonneg _).trans hx.1)
      _ = ((N * N' : ℕ) : ℝ) * (B * B') := by push_cast; ring
  · rw [map_mul]
    exact mul_le_mul (hx.2 hw) (hy.2 hw) (w.nonneg _) ((w.nonneg _).trans (hx.2 hw))

theorem bounded_sum_weight_and_valuation_bounds {ι : Type} (s : Finset ι) {N : ℕ} (x : ι → F) {B : ℝ} (h0 : 0 ≤ B)
    (h : ∀ i ∈ s, absolute_value_bound_heights_valuations_kahler w N (x i) B) : absolute_value_bound_heights_valuations_kahler w (s.card * N) (∑ i ∈ s, x i) B := by
  refine ⟨?_, fun hw => ?_⟩
  · calc w (∑ i ∈ s, x i) ≤ ∑ i ∈ s, w (x i) := AbsoluteValue.sum_le w s x
      _ ≤ ∑ _i ∈ s, (N * B : ℝ) := Finset.sum_le_sum fun i hi => (h i hi).1
      _ = ((s.card * N : ℕ) : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]; push_cast; ring
  · classical
    induction s using Finset.induction_on with
    | empty => simpa using h0
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hw _ _).trans (sup_le ((h a (mem_insert_self a s)).2 hw)
        (ih fun i hi => h i (mem_insert_of_mem hi)))

theorem bounded_scalar_division {N : ℕ} {x ρ : F} {B B' : ℝ} (hρ : ρ ≠ 0) (h : absolute_value_bound_heights_valuations_kahler w N (ρ * x) B')
    (hB : B' = w ρ * B) : absolute_value_bound_heights_valuations_kahler w N x B := by
  have hp : 0 < w ρ := w.pos hρ
  subst hB
  obtain ⟨h1, h2⟩ := h
  rw [map_mul] at h1 h2
  refine ⟨?_, fun hw => ?_⟩
  · rw [mul_left_comm] at h1
    exact le_of_mul_le_mul_left h1 hp
  · exact le_of_mul_le_mul_left (h2 hw) hp

theorem eval_bounded_by_coefficients (p : F[X]) {n : ℕ} {z : F} {ν : ℝ} (hn : p.natDegree ≤ n)
    (hp : ∀ j, w (p.coeff j) ≤ ν) (hz : w z ≤ 1) (hν : 0 ≤ ν) : absolute_value_bound_heights_valuations_kahler w (n + 1) (p.eval z) ν := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hn)]
  have := bounded_sum_weight_and_valuation_bounds w (Finset.range (n + 1)) (fun i => p.coeff i * z ^ i) hν fun i _ =>
    weight_bound_implies_bounded_at_one w (by
      rw [map_mul, map_pow]
      calc w (p.coeff i) * w z ^ i ≤ ν * 1 :=
            mul_le_mul (hp i) (pow_le_one₀ (w.nonneg _) hz) (by positivity) hν
        _ = ν := mul_one ν)
  simpa using this

theorem valuation_mul_bound_product {N N₂ : ℕ} {x d u : F} {B B₂ : ℝ} (h : absolute_value_bound_heights_valuations_kahler w N x (B * w d))
    (hu : absolute_value_bound_heights_valuations_kahler w N₂ u B₂) (hu0 : u ≠ 0) (hB : 0 ≤ B) :
    absolute_value_bound_heights_valuations_kahler w (N * N₂) x (B * B₂ * w (d / u)) := by
  have hd : w d = w (d / u) * w u := by rw [← map_mul, div_mul_cancel₀ d hu0]
  rw [hd] at h
  refine ⟨?_, fun hw => ?_⟩
  · calc w x ≤ N * (B * (w (d / u) * w u)) := h.1
      _ ≤ N * (B * (w (d / u) * (N₂ * B₂))) := by gcongr; exact hu.1
      _ = ((N * N₂ : ℕ) : ℝ) * (B * B₂ * w (d / u)) := by push_cast; ring
  · calc w x ≤ B * (w (d / u) * w u) := h.2 hw
      _ ≤ B * (w (d / u) * B₂) := by gcongr; exact hu.2 hw
      _ = B * B₂ * w (d / u) := by ring

theorem nonarchimedean_w_x_plus_one_eq_one {x : F} (hw : IsNonarchimedean w) (hx : w x < 1) : w (x + 1) = 1 := by
  apply le_antisymm
  · exact (hw x 1).trans (sup_le hx.le (by simp))
  · by_contra hlt'
    have hlt := lt_of_not_ge hlt'
    have h1 : w ((x + 1) + -x) ≤ w (x + 1) ⊔ w (-x) := hw _ _
    rw [map_neg_eq_map, add_neg_cancel_comm, map_one] at h1
    exact absurd h1 (not_le.2 (sup_lt_iff.2 ⟨hlt, hx⟩))

theorem valuation_sum_polynomial_eval_bound {m n G₃ : ℕ} {ι : Type} [Fintype ι] {z : F} {ν M : ℝ}
    (c : Fin (m + 1) → ι → F[X]) (e : Fin (m + 1) → F) (v : ι → F) (hz : w z ≤ 1) (hν : 1 ≤ ν)
    (hc : ∀ l i, (c l i).natDegree ≤ n ∧ ∀ j, w ((c l i).coeff j) ≤ ν)
    (he : ∀ l, absolute_value_bound_heights_valuations_kahler w G₃ (e l) (ν ^ G₃)) (boolean_component_weight : ∀ i, w (v i) ≤ M) (hM : 0 ≤ M) :
    absolute_value_bound_heights_valuations_kahler w ((m + 1) * (Fintype.card ι * ((n + 1) * G₃ * 1))) (∑ l, ∑ i, (c l i).eval z * e l * v i)
      (ν * ν ^ G₃ * M) := by
  have h_nonneg_5 : (0 : ℝ) ≤ ν := zero_le_one.trans hν
  have hB : 0 ≤ ν * ν ^ G₃ * M := by positivity
  have := bounded_sum_weight_and_valuation_bounds w univ _ hB fun l _ => bounded_sum_weight_and_valuation_bounds w univ _ hB fun i _ =>
    bounded_product_weight_and_valuation_bounds w (bounded_product_weight_and_valuation_bounds w (eval_bounded_by_coefficients w (c l i) (hc l i).1 (hc l i).2 hz h_nonneg_5) (he l))
      (weight_bound_implies_bounded_at_one w (boolean_component_weight i))
  simpa using this
end Bounds

section Values
variable {F K : Type} [Field F] [Field K] [Algebra F K]

def is_valuative_ring_hom (O : upper_range_set F K) : Prop := ∃ φ : O.1 →+* F, (∀ f : O.1, φ f = valuation_apply_x O f) ∧
  (∀ c : F, valuation_apply_x O (algebraMap F K c) = c) ∧ ∀ f, valuation_apply_x O f ≠ 0 → f⁻¹ ∈ O.1

variable {O : upper_range_set F K}

theorem valuative_ring_hom_add (hO : is_valuative_ring_hom O) {f g : K} (hf : f ∈ O.1) (hg : g ∈ O.1) :
    valuation_apply_x O (f + g) = valuation_apply_x O f + valuation_apply_x O g := by
  obtain ⟨φ, hφ, -⟩ := hO
  have := map_add φ ⟨f, hf⟩ ⟨g, hg⟩
  rw [hφ, hφ, hφ] at this
  exact this

theorem valuative_ring_hom_mul (hO : is_valuative_ring_hom O) {f g : K} (hf : f ∈ O.1) (hg : g ∈ O.1) :
    valuation_apply_x O (f * g) = valuation_apply_x O f * valuation_apply_x O g := by
  obtain ⟨φ, hφ, -⟩ := hO
  have := map_mul φ ⟨f, hf⟩ ⟨g, hg⟩
  rw [hφ, hφ, hφ] at this
  exact this

theorem residue_map_on_base_field (hO : is_valuative_ring_hom O) (c : F) : valuation_apply_x O (algebraMap F K c) = c := by
  obtain ⟨-, -, h, -⟩ := hO
  exact h c

theorem valuative_ring_hom_zero (hO : is_valuative_ring_hom O) : valuation_apply_x O 0 = 0 := by
  simpa using residue_map_on_base_field hO 0

theorem valuative_ring_hom_one (hO : is_valuative_ring_hom O) : valuation_apply_x O 1 = 1 := by
  simpa using residue_map_on_base_field hO 1

theorem valuative_ring_hom_pow (hO : is_valuative_ring_hom O) {f : K} (hf : f ∈ O.1) (n : ℕ) :
    valuation_apply_x O (f ^ n) = valuation_apply_x O f ^ n := by
  induction n with
  | zero => simpa using valuative_ring_hom_one hO
  | succ n ih => rw [pow_succ, valuative_ring_hom_mul hO (pow_mem hf n) hf, ih, pow_succ]

theorem valuation_finset_sum_preservation_heights_valuations_kahler (hO : is_valuative_ring_hom O) {ι : Type} (s : Finset ι) (f : ι → K)
    (hf : ∀ i ∈ s, f i ∈ O.1) :
    (∑ i ∈ s, f i) ∈ O.1 ∧ valuation_apply_x O (∑ i ∈ s, f i) = ∑ i ∈ s, valuation_apply_x O (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using valuative_ring_hom_zero hO
  | insert a s ha ih =>
    have ih' := ih fun i hi => hf i (mem_insert_of_mem hi)
    have bilinear_form_add_left_pointwise_product_bilinear_shift := hf a (mem_insert_self a s)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨add_mem bilinear_form_add_left_pointwise_product_bilinear_shift ih'.1, by rw [valuative_ring_hom_add hO bilinear_form_add_left_pointwise_product_bilinear_shift ih'.1, ih'.2]⟩

theorem valuative_ring_hom_inv (hO : is_valuative_ring_hom O) {f : K} (hf : f ∈ O.1) (h : valuation_apply_x O f ≠ 0) :
    f⁻¹ ∈ O.1 ∧ valuation_apply_x O f⁻¹ = (valuation_apply_x O f)⁻¹ := by
  have hi : f⁻¹ ∈ O.1 := by
    obtain ⟨-, -, -, h'⟩ := hO
    exact h' f h
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by
    rintro rfl
    exact h (valuative_ring_hom_zero hO)
  refine ⟨hi, ?_⟩
  have := valuative_ring_hom_mul hO hf hi
  rw [mul_inv_cancel₀ rational_in_zmultiples_implies_zero, valuative_ring_hom_one hO] at this
  exact eq_inv_of_mul_eq_one_right this.symm

theorem valuative_ring_hom_div (hO : is_valuative_ring_hom O) {f g : K} (hf : f ∈ O.1) (hg : g ∈ O.1)
    (h : valuation_apply_x O g ≠ 0) : valuation_apply_x O (f / g) = valuation_apply_x O f / valuation_apply_x O g := by
  obtain ⟨hi, boolean_component_weight⟩ := valuative_ring_hom_inv hO hg h
  rw [div_eq_mul_inv, valuative_ring_hom_mul hO hf hi, boolean_component_weight, div_eq_mul_inv]

theorem valuation_aeval_preservation_heights_valuations_kahler (hO : is_valuative_ring_hom O) {x : K} (hx : x ∈ O.1) (p : F[X]) :
    aeval x p ∈ O.1 ∧ valuation_apply_x O (aeval x p) = p.eval (valuation_apply_x O x) := by
  refine Polynomial.induction_on p (fun a => ?_) (fun p q hp hq => ?_) (fun n a h => ?_)
  · simpa using And.intro (O.2.1 a) (residue_map_on_base_field hO a)
  · rw [map_add, eval_add]
    exact ⟨add_mem hp.1 hq.1, by rw [valuative_ring_hom_add hO hp.1 hq.1, hp.2, hq.2]⟩
  · have e : aeval x (C a * X ^ (n + 1)) = aeval x (C a * X ^ n) * x := by
      simp [pow_succ, mul_assoc]
    have e' : (C a * X ^ (n + 1)).eval (valuation_apply_x O x) =
        (C a * X ^ n).eval (valuation_apply_x O x) * valuation_apply_x O x := by
      simp [pow_succ, mul_assoc]
    rw [e, e']
    exact ⟨mul_mem h.1 hx, by rw [valuative_ring_hom_mul hO h.1 hx, h.2]⟩

theorem valuative_ring_hom_double_sum_aeval (hO : is_valuative_ring_hom O) {ι : Type} [Fintype ι] {m : ℕ} {x : K} (hx : x ∈ O.1)
    (c : Fin (m + 1) → ι → F[X]) (e : Fin (m + 1) → K) (v : ι → K) (he : ∀ l, e l ∈ O.1)
    (boolean_component_weight : ∀ i, v i ∈ O.1) :
    valuation_apply_x O (∑ l, ∑ i, aeval x (c l i) * e l * v i) =
      ∑ l, ∑ i, (c l i).eval (valuation_apply_x O x) * valuation_apply_x O (e l) * valuation_apply_x O (v i) := by
  have log_height_bound_2 : ∀ l i, aeval x (c l i) * e l * v i ∈ O.1 ∧
      valuation_apply_x O (aeval x (c l i) * e l * v i) =
        (c l i).eval (valuation_apply_x O x) * valuation_apply_x O (e l) * valuation_apply_x O (v i) := by
    intro l i
    have h1 := valuation_aeval_preservation_heights_valuations_kahler hO hx (c l i)
    refine ⟨mul_mem (mul_mem h1.1 (he l)) (boolean_component_weight i), ?_⟩
    rw [valuative_ring_hom_mul hO (mul_mem h1.1 (he l)) (boolean_component_weight i), valuative_ring_hom_mul hO h1.1 (he l), h1.2]
  have height_bound_bilinear : ∀ l, (∑ i, aeval x (c l i) * e l * v i) ∈ O.1 ∧
      valuation_apply_x O (∑ i, aeval x (c l i) * e l * v i) =
        ∑ i, (c l i).eval (valuation_apply_x O x) * valuation_apply_x O (e l) * valuation_apply_x O (v i) := by
    intro l
    obtain ⟨h1, h2⟩ := valuation_finset_sum_preservation_heights_valuations_kahler hO univ _ fun i _ => (log_height_bound_2 l i).1
    exact ⟨h1, by rw [h2]; exact Finset.sum_congr rfl fun i _ => (log_height_bound_2 l i).2⟩
  obtain ⟨-, h2⟩ := valuation_finset_sum_preservation_heights_valuations_kahler hO univ _ fun l _ => (height_bound_bilinear l).1
  rw [h2]
  exact Finset.sum_congr rfl fun l _ => (height_bound_bilinear l).2
end Values

section congruence_modulus_condition
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

theorem height_nonneg_height_reduction_main_theorem (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem ht_of_zero_or_one_le_H {x : F} {H : ℝ} (hx : x = 0 ∨ x = 1) (hH : 0 ≤ H) :
    ht x ≤ H := by
  rcases hx with rfl | rfl <;> simpa [ht, Height.logHeight₁_zero, Height.logHeight₁_one] using hH

theorem condition_monotone_in_parameters {t y f : K} {g g' : ℕ} {H H' : ℝ} (h : homogeneous_eval_membership_relation F t y g H f) (hg : g ≤ g')
    (hH : H ≤ H') : homogeneous_eval_membership_relation F t y g' H' f := by
  obtain ⟨A, B, hB, hA, h_l1_norm_height, h_chart_def, hBc, he⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, h_l1_norm_height.trans hg,
    fun i j => (h_chart_def i j).trans hH, fun j => (hBc j).trans hH, he⟩

theorem identity_height_bound {t y : K} {g : ℕ} {H : ℝ} (hg : 1 ≤ g) (hH : 0 ≤ H) : homogeneous_eval_membership_relation F t y g H t := by
  refine ⟨C X, 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => ?_, fun j => ?_, by simp⟩
  · rw [coeff_C]
    split_ifs <;> simp [hg]
  · apply ht_of_zero_or_one_le_H _ hH
    rw [coeff_C]
    split_ifs
    · rw [coeff_X]
      split_ifs <;> simp
    · simp
  · apply ht_of_zero_or_one_le_H _ hH
    rw [coeff_one]
    split_ifs <;> simp

theorem predicate_inverse_power {t y : K} {g : ℕ} {H : ℝ} (height_of_finite_family_nonneg : t ≠ 0) {n : ℕ} (hn : n ≤ g)
    (hH : 0 ≤ H) : homogeneous_eval_membership_relation F t y g H (t ^ n)⁻¹ := by
  refine ⟨1, X ^ n, pow_ne_zero _ X_ne_zero, ⟨by simp, fun i => ?_⟩, by simpa using hn,
    fun i j => ?_, fun j => ?_, by simp [height_of_finite_family_nonneg]⟩
  · rw [coeff_one]
    split_ifs <;> simp
  · apply ht_of_zero_or_one_le_H _ hH
    rw [coeff_one]
    split_ifs
    · rw [coeff_one]
      split_ifs <;> simp
    · simp
  · apply ht_of_zero_or_one_le_H _ hH
    rw [coeff_X_pow]
    split_ifs <;> simp
end congruence_modulus_condition

section Point
variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem main_bound_existence_weight_and_valuation_bounds (𝓑 : witt_polynomial_data F K) {O : upper_range_set F K} (hO : is_valuative_ring_hom O)
    (w : AbsoluteValue F ℝ) {ν : ℝ} (hν : 1 ≤ ν) {n G₃ : ℕ} {x r : K} (hx : x ∈ O.1)
    (hxw : w (valuation_apply_x O x) ≤ 1) (hr : r ∈ O.1) (hr0 : valuation_apply_x O r ≠ 0) (e : Fin (𝓑.m + 1) → K)
    (he : ∀ l, e l ∈ O.1 ∧ absolute_value_bound_heights_valuations_kahler w G₃ (valuation_apply_x O (e l)) (ν ^ G₃)) (gen v : Option (Fin (𝓑.m + 1)) → K)
    (hgen : ∀ i, gen i ∈ O.1 ∧ 𝓑.D (gen i) ∈ O.1 ∧ absolute_value_bound_heights_valuations_kahler w G₃ (valuation_apply_x O (gen i)) (ν ^ G₃))
    (boolean_component_weight : ∀ i, v i ∈ O.1 ∧ w (valuation_apply_x O (v i)) = w (valuation_apply_x O r) * w (valuation_apply_x O (𝓑.D (gen i))))
    (hpos : ∃ i, valuation_apply_x O (𝓑.D (gen i)) ≠ 0) (kernel_nonzero : ∀ i, 𝓑.D (gen i) ≠ 0 → valuation_apply_x O (gen i) ≠ 0)
    (h_remainder_6 : ∀ a, 𝓑.s a ∈ O.1) (alg_map_in_oval : ∀ a b, 𝓑.bracket_of_sections a b ∈ O.1)
    (hs : ∀ a, ∃ c : Fin (𝓑.m + 1) → Option (Fin (𝓑.m + 1)) → F[X],
      (∀ l i, (c l i).natDegree ≤ n ∧ ∀ j, w ((c l i).coeff j) ≤ ν) ∧
        r * 𝓑.s a = ∑ l, ∑ i, aeval x (c l i) * e l * v i)
    (hW : ∀ a b, ∃ c : Fin (𝓑.m + 1) →
        Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) → F[X],
      (∀ l i, (c l i).natDegree ≤ n ∧ ∀ j, w ((c l i).coeff j) ≤ ν) ∧
        r ^ 3 * 𝓑.bracket_of_sections a b = ∑ l, ∑ i, aeval x (c l i) * e l * triple_product_heights_valuations_kahler v i) :
    ∃ i, 𝓑.D (gen i) ≠ 0 ∧
      (∀ a, absolute_value_bound_heights_valuations_kahler w ((𝓑.m + 1) * ((𝓑.m + 1 + 1) * ((n + 1) * G₃ * 1)) * G₃) (valuation_apply_x O (𝓑.s a))
        (ν ^ (1 + G₃ + G₃) * w (valuation_apply_x O (𝓑.D (gen i) / gen i)))) ∧
      (ν = 1 → IsNonarchimedean w → ∃ u, (u = gen i ∨ u = gen i + 1) ∧ w (valuation_apply_x O u) = 1 ∧
        𝓑.D u = 𝓑.D (gen i) ∧ ∀ a b, w (valuation_apply_x O (𝓑.s a)) ≤ w (valuation_apply_x O (𝓑.D u)) ∧
          w (valuation_apply_x O (𝓑.bracket_of_sections a b)) ≤ w (valuation_apply_x O (𝓑.D u)) ^ 3) := by
  classical
  obtain ⟨i₀, -, hmax⟩ :=
    Finset.exists_max_image univ (fun i => w (valuation_apply_x O (𝓑.D (gen i)))) univ_nonempty
  obtain ⟨i₁, hi₁⟩ := hpos
  have hM : 0 < w (valuation_apply_x O (𝓑.D (gen i₀))) := lt_of_lt_of_le (w.pos hi₁) (hmax i₁ (mem_univ _))
  have hD0 : 𝓑.D (gen i₀) ≠ 0 := by
    intro h
    rw [h, valuative_ring_hom_zero hO, map_zero] at hM
    exact lt_irrefl _ hM
  have hg0 := kernel_nonzero i₀ hD0
  have hrw : 0 < w (valuation_apply_x O r) := w.pos hr0
  have norm_bound_2 : ∀ i, w (valuation_apply_x O (v i)) ≤ w (valuation_apply_x O r) * w (valuation_apply_x O (𝓑.D (gen i₀))) := fun i => by
    rw [(boolean_component_weight i).2]
    exact mul_le_mul_of_nonneg_left (hmax i (mem_univ _)) hrw.le
  have h_nonneg_5 : (0 : ℝ) ≤ ν := zero_le_one.trans hν
  have group_convolution_form : ∀ a, absolute_value_bound_heights_valuations_kahler w ((𝓑.m + 1) * ((𝓑.m + 1 + 1) * ((n + 1) * G₃ * 1))) (valuation_apply_x O (𝓑.s a))
      (ν * ν ^ G₃ * w (valuation_apply_x O (𝓑.D (gen i₀)))) := by
    intro a
    obtain ⟨c, hc, heq⟩ := hs a
    have h2 := valuation_sum_polynomial_eval_bound w c (fun l => valuation_apply_x O (e l)) (fun i => valuation_apply_x O (v i)) hxw hν hc
      (fun l => (he l).2) norm_bound_2 (by positivity)
    rw [← valuative_ring_hom_double_sum_aeval hO hx c e v (fun l => (he l).1) (fun i => (boolean_component_weight i).1), ← heq,
      valuative_ring_hom_mul hO hr (h_remainder_6 a), Fintype.card_option, Fintype.card_fin] at h2
    exact bounded_scalar_division w hr0 h2 (by ring)
  refine ⟨i₀, hD0, fun a => ?_, fun h1 hw => ?_⟩
  · have := valuation_mul_bound_product w (group_convolution_form a) (hgen i₀).2.2 hg0 (by positivity)
    rw [← valuative_ring_hom_div hO (hgen i₀).2.1 (hgen i₀).1 hg0] at this
    have hp : ν ^ (1 + G₃ + G₃) = ν * ν ^ G₃ * ν ^ G₃ := by ring
    rw [hp]
    exact this
  · subst h1
    have h_approx_bound_9 : w (valuation_apply_x O (gen i₀)) ≤ 1 := by simpa using (hgen i₀).2.2.2 hw
    have h_submodule_eq_pull : ∀ a, w (valuation_apply_x O (𝓑.s a)) ≤ w (valuation_apply_x O (𝓑.D (gen i₀))) := fun a => by
      simpa using (group_convolution_form a).2 hw
    have hwr : ∀ a b, w (valuation_apply_x O (𝓑.bracket_of_sections a b)) ≤ w (valuation_apply_x O (𝓑.D (gen i₀))) ^ 3 := by
      intro a b
      obtain ⟨c, hc, heq⟩ := hW a b
      have hX : 0 ≤ w (valuation_apply_x O r) * w (valuation_apply_x O (𝓑.D (gen i₀))) := by positivity
      have pred_trace : ∀ i, triple_product_heights_valuations_kahler v i ∈ O.1 ∧
          w (valuation_apply_x O (triple_product_heights_valuations_kahler v i)) ≤ (w (valuation_apply_x O r) * w (valuation_apply_x O (𝓑.D (gen i₀)))) ^ 3 := by
        intro i
        have height_zero_one_bound := mul_mem (boolean_component_weight i.1).1 (boolean_component_weight i.2.1).1
        refine ⟨mul_mem height_zero_one_bound (boolean_component_weight i.2.2).1, ?_⟩
        simp only [triple_product_heights_valuations_kahler]
        rw [valuative_ring_hom_mul hO height_zero_one_bound (boolean_component_weight i.2.2).1, valuative_ring_hom_mul hO (boolean_component_weight i.1).1 (boolean_component_weight i.2.1).1, map_mul,
          map_mul, pow_three, ← mul_assoc]
        exact mul_le_mul (mul_le_mul (norm_bound_2 _) (norm_bound_2 _) (w.nonneg _) hX) (norm_bound_2 _) (w.nonneg _)
          (mul_nonneg hX hX)
      have h2 := valuation_sum_polynomial_eval_bound w c (fun l => valuation_apply_x O (e l))
        (fun i => valuation_apply_x O (triple_product_heights_valuations_kahler v i)) hxw le_rfl hc (fun l => (he l).2)
        (fun i => (pred_trace i).2) (by positivity)
      rw [← valuative_ring_hom_double_sum_aeval hO hx c e _ (fun l => (he l).1) (fun i => (pred_trace i).1), ← heq,
        valuative_ring_hom_mul hO (pow_mem hr 3) (alg_map_in_oval a b), valuative_ring_hom_pow hO hr] at h2
      exact (bounded_scalar_division w (pow_ne_zero 3 hr0) h2 (B := w (valuation_apply_x O (𝓑.D (gen i₀))) ^ 3)
        (by rw [map_pow]; ring)).2 hw
    rcases eq_or_lt_of_le h_approx_bound_9 with h | h
    · exact ⟨gen i₀, .inl rfl, h, rfl, fun a b => ⟨h_submodule_eq_pull a, hwr a b⟩⟩
    · have hD1 : 𝓑.D (gen i₀ + 1) = 𝓑.D (gen i₀) := by
        rw [map_add, Derivation.map_one_eq_zero, add_zero]
      refine ⟨gen i₀ + 1, .inr rfl, ?_, hD1, fun a b => ?_⟩
      · rw [valuative_ring_hom_add hO (hgen i₀).1 (one_mem _), valuative_ring_hom_one hO]
        exact nonarchimedean_w_x_plus_one_eq_one w hw h
      · rw [hD1]
        exact ⟨h_submodule_eq_pull a, hwr a b⟩
end Point

end valuation_height_bounds_4.heights_valuations_kahler.weight_and_valuation_bounds
