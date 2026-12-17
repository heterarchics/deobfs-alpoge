module
public import Proofs.torsion_height_sign_consistency
public import Proofs.log_height_subadditivity
public import Proofs.height_subadditivity
public import Proofs.height_normalization

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open Polynomial

private theorem mult_multiplicative_on_sum {s : ℕ} {x : Fin s → ℂ} (hx : ∀ j, x j ≠ 0)
    (v w : Fin s → ℤ) : monomial_product_height_and_lattice_definitions x (v + w) = monomial_product_height_and_lattice_definitions x v * monomial_product_height_and_lattice_definitions x w := by
  simp only [monomial_product_height_and_lattice_definitions, Pi.add_apply, zpow_add₀ (hx _), Finset.prod_mul_distrib]

private theorem mult_single_index {s : ℕ} (x : Fin s → ℂ) (j : Fin s) (k : ℤ) :
    monomial_product_height_and_lattice_definitions x (Pi.single j k) = x j ^ k := by
  unfold monomial_product_height_and_lattice_definitions
  rw [Finset.prod_eq_single j]
  · simp
  · intro l _ hl
    simp [Pi.single_eq_of_ne hl]
  · simp

private def adjusted_exponent_height_and_lattice_definitions (D : ℕ) (t : ℤ) : ℤ := max 0 (2 * |t| - D)

private def total_adjusted_exponent {s : ℕ} (D : ℕ) (v : Fin s → ℤ) : ℤ := ∑ j, adjusted_exponent_height_and_lattice_definitions D (v j)

private def count_outside_range {s : ℕ} (D : ℕ) (v : Fin s → ℤ) : ℤ :=
  ((Finset.univ.filter fun j => ¬(-(D : ℤ) ≤ v j ∧ v j < D)).card : ℤ)

private def composite_energy {s : ℕ} (D : ℕ) (v : Fin s → ℤ) : ℤ :=
  total_adjusted_exponent D v * (s + 1) + count_outside_range D v

private theorem aux_f_nonneg (D : ℕ) (t : ℤ) : 0 ≤ adjusted_exponent_height_and_lattice_definitions D t := le_max_left _ _

private theorem aux_f_vec_nonneg {s : ℕ} (D : ℕ) (v : Fin s → ℤ) : 0 ≤ total_adjusted_exponent D v :=
  Finset.sum_nonneg fun j _ => aux_f_nonneg D (v j)

private theorem aux_g_vec_le_length {s : ℕ} (D : ℕ) (v : Fin s → ℤ) : count_outside_range D v ≤ s := by
  unfold count_outside_range
  have := Finset.card_filter_le (Finset.univ : Finset (Fin s))
    (fun j => ¬(-(D : ℤ) ≤ v j ∧ v j < D))
  simp only [Finset.card_univ, Fintype.card_fin] at this
  exact_mod_cast this

private theorem composite_energy_nonneg {s : ℕ} (D : ℕ) (v : Fin s → ℤ) :
    0 ≤ composite_energy D v := by
  unfold composite_energy count_outside_range
  have := aux_f_vec_nonneg D v
  positivity

private theorem aux_f_vec_monotone_shift {s : ℕ} (D : ℕ) (v w : Fin s → ℤ) (j : Fin s) (a b : ℤ)
    (hle : ∀ l, adjusted_exponent_height_and_lattice_definitions D (w l) ≤ adjusted_exponent_height_and_lattice_definitions D (v l) + b - if l = j then a else 0) :
    total_adjusted_exponent D w ≤ total_adjusted_exponent D v + s * b - a := by
  unfold total_adjusted_exponent
  calc ∑ l, adjusted_exponent_height_and_lattice_definitions D (w l) ≤ ∑ l, (adjusted_exponent_height_and_lattice_definitions D (v l) + b - if l = j then a else 0) :=
        Finset.sum_le_sum fun l _ => hle l
    _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp

private theorem energy_strictly_increasing {s : ℕ} (D : ℕ) (v w : Fin s → ℤ)
    (h : total_adjusted_exponent D w + 1 ≤ total_adjusted_exponent D v) : composite_energy D w < composite_energy D v := by
  unfold composite_energy
  have h1 := aux_g_vec_le_length D w
  have h2 : 0 ≤ count_outside_range D v := by unfold count_outside_range; positivity
  have h3 : total_adjusted_exponent D w * (s + 1) ≤ (total_adjusted_exponent D v - 1) * (s + 1) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  nlinarith

private theorem f_shift_down_by_2D (D : ℕ) (t : ℤ) (ht : (D : ℤ) ≤ t) :
    adjusted_exponent_height_and_lattice_definitions D (t + -(2 * D : ℤ)) ≤ adjusted_exponent_height_and_lattice_definitions D t + 0 - 0 := by
  unfold adjusted_exponent_height_and_lattice_definitions
  rcases abs_cases t with h | h <;> rcases abs_cases (t + -(2 * D : ℤ)) with h' | h' <;> omega

private theorem f_shift_down_by_2D_strict (D : ℕ) (t : ℤ) (hD : 1 ≤ D) (ht : 2 * (D : ℤ) ≤ t) :
    adjusted_exponent_height_and_lattice_definitions D (t + -(2 * D : ℤ)) ≤ adjusted_exponent_height_and_lattice_definitions D t + 0 - 1 := by
  unfold adjusted_exponent_height_and_lattice_definitions
  rcases abs_cases t with h | h <;> rcases abs_cases (t + -(2 * D : ℤ)) with h' | h' <;> omega

private theorem f_shift_up_by_2D (D : ℕ) (t : ℤ) (ht : t < -(D : ℤ)) :
    adjusted_exponent_height_and_lattice_definitions D (t + (2 * D : ℤ)) ≤ adjusted_exponent_height_and_lattice_definitions D t + 0 - 0 := by
  unfold adjusted_exponent_height_and_lattice_definitions
  rcases abs_cases t with h | h <;> rcases abs_cases (t + (2 * D : ℤ)) with h' | h' <;> omega

private theorem f_shift_up_by_2D_strict (D : ℕ) (t : ℤ) (hD : 1 ≤ D) (ht : t < -(2 * D : ℤ)) :
    adjusted_exponent_height_and_lattice_definitions D (t + (2 * D : ℤ)) ≤ adjusted_exponent_height_and_lattice_definitions D t + 0 - 1 := by
  unfold adjusted_exponent_height_and_lattice_definitions
  rcases abs_cases t with h | h <;> rcases abs_cases (t + (2 * D : ℤ)) with h' | h' <;> omega

private theorem f_shift_down_by_D_plus_perturbation (D D₀ : ℕ) (t f : ℤ) (ht : (D : ℤ) ≤ t) (hf : |f| ≤ D₀) :
    adjusted_exponent_height_and_lattice_definitions D (t + -(D : ℤ) + f) ≤ adjusted_exponent_height_and_lattice_definitions D t + 2 * D₀ - D := by
  unfold adjusted_exponent_height_and_lattice_definitions
  rcases abs_cases f with hf' | hf' <;> rcases abs_cases t with h | h <;>
    rcases abs_cases (t + -(D : ℤ) + f) with h' | h' <;> omega

private theorem f_shift_up_by_D_plus_perturbation (D D₀ : ℕ) (t f : ℤ) (ht : t < -(D : ℤ)) (hf : |f| ≤ D₀) :
    adjusted_exponent_height_and_lattice_definitions D (t + (D : ℤ) + f) ≤ adjusted_exponent_height_and_lattice_definitions D t + 2 * D₀ - D := by
  unfold adjusted_exponent_height_and_lattice_definitions
  rcases abs_cases f with hf' | hf' <;> rcases abs_cases t with h | h <;>
    rcases abs_cases (t + (D : ℤ) + f) with h' | h' <;> omega

private theorem f_perturbation_bound (D D₀ : ℕ) (t f : ℤ) (hf : |f| ≤ D₀) :
    adjusted_exponent_height_and_lattice_definitions D (t + f) ≤ adjusted_exponent_height_and_lattice_definitions D t + 2 * D₀ - 0 := by
  unfold adjusted_exponent_height_and_lattice_definitions
  rcases abs_cases f with hf' | hf' <;> rcases abs_cases t with h | h <;>
    rcases abs_cases (t + f) with h' | h' <;> omega

private theorem energy_decreases_subtract_2D {s : ℕ} (D : ℕ) (hD : 1 ≤ D) (v : Fin s → ℤ)
    (j : Fin s) (hj : (D : ℤ) ≤ v j) :
    composite_energy D (v + Pi.single j (-(2 * D : ℤ))) < composite_energy D v := by
  by_cases h_integrable_4 : 2 * (D : ℤ) ≤ v j
  · apply energy_strictly_increasing
    have := aux_f_vec_monotone_shift D v (v + Pi.single j (-(2 * D : ℤ))) j 1 0 (fun l => by
      by_cases hl : l = j
      · subst hl; simpa using f_shift_down_by_2D_strict D (v l) hD h_integrable_4
      · simp [hl])
    linarith
  · have hΦ := aux_f_vec_monotone_shift D v (v + Pi.single j (-(2 * D : ℤ))) j 0 0 (fun l => by
      by_cases hl : l = j
      · subst hl; simpa using f_shift_down_by_2D D (v l) hj
      · simp [hl])
    have hout : count_outside_range D (v + Pi.single j (-(2 * D : ℤ))) < count_outside_range D v := by
      unfold count_outside_range
      have hss : (Finset.univ.filter fun l =>
          ¬(-(D : ℤ) ≤ (v + Pi.single j (-(2 * D : ℤ)) : Fin s → ℤ) l ∧
          (v + Pi.single j (-(2 * D : ℤ)) : Fin s → ℤ) l < D)) ⊂
          Finset.univ.filter fun l => ¬(-(D : ℤ) ≤ v l ∧ v l < D) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨j, by simp; omega, by simp; omega⟩
        · intro l hl
          by_cases hlj : l = j
          · subst hlj; simp at hl; omega
          · simpa [Pi.single_eq_of_ne hlj] using hl
      exact_mod_cast Finset.card_lt_card hss
    unfold composite_energy
    have : total_adjusted_exponent D (v + Pi.single j (-(2 * D : ℤ))) * (s + 1) ≤ total_adjusted_exponent D v * (s + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith

private theorem energy_decreases_add_2D {s : ℕ} (D : ℕ) (hD : 1 ≤ D) (v : Fin s → ℤ)
    (j : Fin s) (hj : v j < -(D : ℤ)) :
    composite_energy D (v + Pi.single j (2 * D : ℤ)) < composite_energy D v := by
  by_cases h_integrable_4 : v j < -(2 * D : ℤ)
  · apply energy_strictly_increasing
    have := aux_f_vec_monotone_shift D v (v + Pi.single j (2 * D : ℤ)) j 1 0 (fun l => by
      by_cases hl : l = j
      · subst hl; simpa using f_shift_up_by_2D_strict D (v l) hD h_integrable_4
      · simp [hl])
    linarith
  · have hΦ := aux_f_vec_monotone_shift D v (v + Pi.single j (2 * D : ℤ)) j 0 0 (fun l => by
      by_cases hl : l = j
      · subst hl; simpa using f_shift_up_by_2D D (v l) hj
      · simp [hl])
    have hout : count_outside_range D (v + Pi.single j (2 * D : ℤ)) < count_outside_range D v := by
      unfold count_outside_range
      have hss : (Finset.univ.filter fun l =>
          ¬(-(D : ℤ) ≤ (v + Pi.single j (2 * D : ℤ) : Fin s → ℤ) l ∧
          (v + Pi.single j (2 * D : ℤ) : Fin s → ℤ) l < D)) ⊂
          Finset.univ.filter fun l => ¬(-(D : ℤ) ≤ v l ∧ v l < D) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨j, by simp; omega, by simp; omega⟩
        · intro l hl
          by_cases hlj : l = j
          · subst hlj; simp at hl; omega
          · simpa [Pi.single_eq_of_ne hlj] using hl
      exact_mod_cast Finset.card_lt_card hss
    unfold composite_energy
    have : total_adjusted_exponent D (v + Pi.single j (2 * D : ℤ)) * (s + 1) ≤ total_adjusted_exponent D v * (s + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith

private theorem decrease_potential_by_subtracting_large_value {s : ℕ} (D D₀ : ℕ) (hD : (D : ℤ) = 2 * s * D₀ + 1)
    (v f : Fin s → ℤ) (j : Fin s) (hj : (D : ℤ) ≤ v j) (hf : ∀ l, |f l| ≤ D₀) :
    composite_energy D (v + Pi.single j (-(D : ℤ)) + f) < composite_energy D v := by
  apply energy_strictly_increasing
  have := aux_f_vec_monotone_shift D v (v + Pi.single j (-(D : ℤ)) + f) j D (2 * D₀) (fun l => by
    by_cases hl : l = j
    · subst hl; simpa using f_shift_down_by_D_plus_perturbation D D₀ (v l) (f l) hj (hf l)
    · simpa [hl, Pi.single_eq_of_ne hl] using f_perturbation_bound D D₀ (v l) (f l) (hf l))
  linarith

private theorem decrease_potential_by_adding_large_value {s : ℕ} (D D₀ : ℕ) (hD : (D : ℤ) = 2 * s * D₀ + 1)
    (v f : Fin s → ℤ) (j : Fin s) (hj : v j < -(D : ℤ)) (hf : ∀ l, |f l| ≤ D₀) :
    composite_energy D (v + Pi.single j (D : ℤ) + f) < composite_energy D v := by
  apply energy_strictly_increasing
  have := aux_f_vec_monotone_shift D v (v + Pi.single j (D : ℤ) + f) j D (2 * D₀) (fun l => by
    by_cases hl : l = j
    · subst hl; simpa using f_shift_up_by_D_plus_perturbation D D₀ (v l) (f l) hj (hf l)
    · simpa [hl, Pi.single_eq_of_ne hl] using f_perturbation_bound D D₀ (v l) (f l) (hf l))
  linarith

private theorem potential_bound_via_decode {s : ℕ} (D₀ : ℕ)
    (a : Fin s → Fin (2 * linear_bound_s_D0 s D₀)) (f : Fin s → ℤ) (hf : ∀ l, |f l| ≤ D₀) :
    composite_energy (linear_bound_s_D0 s D₀) (centered_index_map (linear_bound_s_D0 s D₀) a + f) <
      (bound_s_D0 s D₀ : ℤ) := by
  have hD : ((linear_bound_s_D0 s D₀ : ℕ) : ℤ) = 2 * s * D₀ + 1 := by simp [linear_bound_s_D0]
  have existence_special_eigenvector : ∀ l, adjusted_exponent_height_and_lattice_definitions (linear_bound_s_D0 s D₀) ((centered_index_map (linear_bound_s_D0 s D₀) a + f) l) ≤
      (linear_bound_s_D0 s D₀ : ℤ) + 2 * D₀ := by
    intro l
    have h1 := (a l).isLt
    have h2 := hf l
    simp only [Pi.add_apply, centered_index_map, adjusted_exponent_height_and_lattice_definitions]
    rcases abs_cases (f l) with h | h <;>
      rcases abs_cases (((a l : ℕ) : ℤ) - (linear_bound_s_D0 s D₀ : ℤ) + f l) with h' | h' <;> omega
  have hΦ : total_adjusted_exponent (linear_bound_s_D0 s D₀) (centered_index_map (linear_bound_s_D0 s D₀) a + f) ≤
      s * ((linear_bound_s_D0 s D₀ : ℤ) + 2 * D₀) := by
    unfold total_adjusted_exponent
    calc _ ≤ ∑ _l : Fin s, ((linear_bound_s_D0 s D₀ : ℤ) + 2 * D₀) := Finset.sum_le_sum fun l _ => existence_special_eigenvector l
      _ = _ := by simp
  have hout := aux_g_vec_le_length (linear_bound_s_D0 s D₀) (centered_index_map (linear_bound_s_D0 s D₀) a + f)
  unfold composite_energy
  have hmul : total_adjusted_exponent (linear_bound_s_D0 s D₀) (centered_index_map (linear_bound_s_D0 s D₀) a + f) * (s + 1) ≤
      s * ((linear_bound_s_D0 s D₀ : ℤ) + 2 * D₀) * (s + 1) :=
    mul_le_mul_of_nonneg_right hΦ (by positivity)
  rw [hD] at hmul
  simp only [bound_s_D0]
  push_cast
  nlinarith

private def encode_int_vector_to_fin {s : ℕ} (D : ℕ) (v : Fin s → ℤ) (boolean_component_weight : ∀ j, -(D : ℤ) ≤ v j ∧ v j < D) :
    Fin s → Fin (2 * D) :=
  fun j => ⟨(v j + D).toNat, by have := boolean_component_weight j; omega⟩

private theorem decode_encode_roundtrip_height_and_lattice_definitions {s : ℕ} (D : ℕ) (v : Fin s → ℤ)
    (boolean_component_weight : ∀ j, -(D : ℤ) ≤ v j ∧ v j < D) : centered_index_map D (encode_int_vector_to_fin D v boolean_component_weight) = v := by
  funext j
  have := boolean_component_weight j
  simp only [centered_index_map, encode_int_vector_to_fin]
  omega

private def recursive_polynomial_construction_height_and_lattice_definitions {K : Type} [Field K] {s m : ℕ} (D : ℕ) (c : Fin m → K)
    (e : Fin m → Fin s → ℤ) : ℕ → (Fin s → ℤ) → (Fin s → Fin (2 * D)) → K[X]
  | 0, _ => 0
  | n + 1, v =>
    if boolean_component_weight : ∀ j, -(D : ℤ) ≤ v j ∧ v j < D then Pi.single (encode_int_vector_to_fin D v boolean_component_weight) 1
    else if hu : ∃ j, (D : ℤ) ≤ v j then fun b =>
      recursive_polynomial_construction_height_and_lattice_definitions D c e n (v + Pi.single hu.choose (-(2 * D : ℤ))) b +
        ∑ i, C (-(e i hu.choose : K) * c i) * X *
          recursive_polynomial_construction_height_and_lattice_definitions D c e n (v + Pi.single hu.choose (-(D : ℤ)) + e i) b
    else if hd : ∃ j, v j < -(D : ℤ) then fun b =>
      recursive_polynomial_construction_height_and_lattice_definitions D c e n (v + Pi.single hd.choose (2 * D : ℤ)) b +
        ∑ i, C ((e i hd.choose : K) * c i) * X *
          recursive_polynomial_construction_height_and_lattice_definitions D c e n (v + Pi.single hd.choose (D : ℤ) + e i) b
    else 0

private theorem eval2_linear_combination_distributes {K : Type} [Field K] {m : ℕ} {β : Type} [Fintype β]
    (σ : K →+* ℂ) (u : ℂ) (P : β → K[X]) (Q : Fin m → β → K[X]) (a : Fin m → K) (y : β → ℂ) :
    ∑ b, (P b + ∑ i, C (a i) * X * Q i b).eval₂ σ u * y b =
      ∑ b, (P b).eval₂ σ u * y b + ∑ i, σ (a i) * u * ∑ b, (Q i b).eval₂ σ u * y b := by
  simp only [eval₂_add, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_X, add_mul,
    Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by ring

private theorem recursive_poly_evaluation_identity {K : Type} [Field K] {s m : ℕ} (D D₀ : ℕ)
    (hD : (D : ℤ) = 2 * s * D₀ + 1) (σ : K →+* ℂ) (c : Fin m → K) (e : Fin m → Fin s → ℤ)
    (he : ∀ i j, |e i j| ≤ D₀) (u : ℂ) (x : Fin s → ℂ) (hx : ∀ j, x j ≠ 0)
    (hrel : ∀ j, x j ^ (D : ℤ) - x j ^ (-(D : ℤ)) =
      -u * ∑ i, (e i j : ℂ) * σ (c i) * monomial_product_height_and_lattice_definitions x (e i)) :
    ∀ (n : ℕ) (v : Fin s → ℤ), composite_energy D v < n →
      ∑ b, (recursive_polynomial_construction_height_and_lattice_definitions D c e n v b).eval₂ σ u * monomial_product_height_and_lattice_definitions x (centered_index_map D b) =
        monomial_product_height_and_lattice_definitions x v := by
  intro n
  induction n with
  | zero =>
    intro v boolean_component_weight
    have := composite_energy_nonneg D v
    push_cast at boolean_component_weight
    omega
  | succ n ih =>
    intro v boolean_component_weight
    have hD1 : 1 ≤ D := by
      have h0 : (0 : ℤ) ≤ 2 * s * D₀ := by positivity
      have h1 : (1 : ℤ) ≤ D := by linarith
      exact_mod_cast h1
    have v_none_eq_x : composite_energy D v ≤ n := by push_cast at boolean_component_weight; omega
    rw [recursive_polynomial_construction_height_and_lattice_definitions]
    split_ifs with opaque_X_property_from_group_data hu hd
    · rw [Finset.sum_eq_single (encode_int_vector_to_fin D v opaque_X_property_from_group_data)]
      · simp [decode_encode_roundtrip_height_and_lattice_definitions]
      · intro b _ hb
        simp [Pi.single_eq_of_ne hb]
      · simp
    · rw [eval2_linear_combination_distributes]
      have hj : (D : ℤ) ≤ v hu.choose := hu.choose_spec
      generalize hu.choose = j at hj ⊢
      have log_bound := energy_decreases_subtract_2D D hD1 v j hj
      have depth_bound_hypothesis := fun i => decrease_potential_by_subtracting_large_value D D₀ hD v (e i) j hj (he i)
      rw [ih _ (lt_of_lt_of_le log_bound v_none_eq_x)]
      have cone_witt_cond := fun i => ih _ (lt_of_lt_of_le (depth_bound_hypothesis i) v_none_eq_x)
      simp only [cone_witt_cond]
      have hP : monomial_product_height_and_lattice_definitions x v =
          monomial_product_height_and_lattice_definitions x (v + Pi.single j (-(D : ℤ))) * x j ^ (D : ℤ) := by
        rw [← mult_single_index x j, ← mult_multiplicative_on_sum hx, add_assoc, ← Pi.single_add]
        simp
      have hM : monomial_product_height_and_lattice_definitions x (v + Pi.single j (-(2 * D : ℤ))) =
          monomial_product_height_and_lattice_definitions x (v + Pi.single j (-(D : ℤ))) * x j ^ (-(D : ℤ)) := by
        rw [← mult_single_index x j, ← mult_multiplicative_on_sum hx, add_assoc, ← Pi.single_add]
        congr 3
        ring
      have hr : x j ^ (D : ℤ) = x j ^ (-(D : ℤ)) +
          -u * ∑ i, (e i j : ℂ) * σ (c i) * monomial_product_height_and_lattice_definitions x (e i) := by
        rw [← hrel j]
        ring
      rw [hP, hM, hr]
      simp only [mult_multiplicative_on_sum hx, map_mul, map_neg, map_intCast, mul_add, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    · rw [eval2_linear_combination_distributes]
      have hj : v hd.choose < -(D : ℤ) := hd.choose_spec
      generalize hd.choose = j at hj ⊢
      have log_bound := energy_decreases_add_2D D hD1 v j hj
      have depth_bound_hypothesis := fun i => decrease_potential_by_adding_large_value D D₀ hD v (e i) j hj (he i)
      rw [ih _ (lt_of_lt_of_le log_bound v_none_eq_x)]
      have cone_witt_cond := fun i => ih _ (lt_of_lt_of_le (depth_bound_hypothesis i) v_none_eq_x)
      simp only [cone_witt_cond]
      have hP : monomial_product_height_and_lattice_definitions x v =
          monomial_product_height_and_lattice_definitions x (v + Pi.single j (D : ℤ)) * x j ^ (-(D : ℤ)) := by
        rw [← mult_single_index x j, ← mult_multiplicative_on_sum hx, add_assoc, ← Pi.single_add]
        simp
      have hM : monomial_product_height_and_lattice_definitions x (v + Pi.single j (2 * D : ℤ)) =
          monomial_product_height_and_lattice_definitions x (v + Pi.single j (D : ℤ)) * x j ^ (D : ℤ) := by
        rw [← mult_single_index x j, ← mult_multiplicative_on_sum hx, add_assoc, ← Pi.single_add]
        congr 3
        ring
      have hr : x j ^ (-(D : ℤ)) = x j ^ (D : ℤ) +
          u * ∑ i, (e i j : ℂ) * σ (c i) * monomial_product_height_and_lattice_definitions x (e i) := by
        have := hrel j
        linear_combination -this
      rw [hP, hM, hr]
      simp only [mult_multiplicative_on_sum hx, map_mul, map_intCast, mul_add, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    · exfalso
      apply opaque_X_property_from_group_data
      intro j
      constructor
      · by_contra h
        exact hd ⟨j, by omega⟩
      · by_contra h
        exact hu ⟨j, by omega⟩

private theorem nat_degree_bound_linear_comb {K : Type} [Field K] {m : ℕ} (n : ℕ) (P : K[X])
    (Q : Fin m → K[X]) (a : Fin m → K) (hP : P.natDegree ≤ n) (hQ : ∀ i, (Q i).natDegree ≤ n) :
    (P + ∑ i, C (a i) * X * Q i).natDegree ≤ n + 1 := by
  refine (natDegree_add_le _ _).trans (max_le (hP.trans (Nat.le_succ n)) ?_)
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => natDegree_mul_le.trans ?_
  have h1 : (C (a i) * X : K[X]).natDegree ≤ 1 := natDegree_mul_le.trans (by simp)
  have h2 := hQ i
  omega

private theorem recursive_poly_degree_bound {K : Type} [Field K] {s m : ℕ} (D : ℕ) (c : Fin m → K)
    (e : Fin m → Fin s → ℤ) :
    ∀ (n : ℕ) (v : Fin s → ℤ) (b : Fin s → Fin (2 * D)), (recursive_polynomial_construction_height_and_lattice_definitions D c e n v b).natDegree ≤ n := by
  intro n
  induction n with
  | zero => intro v b; simp [recursive_polynomial_construction_height_and_lattice_definitions]
  | succ n ih =>
    intro v b
    rw [recursive_polynomial_construction_height_and_lattice_definitions]
    split_ifs with opaque_X_property_from_group_data hu hd
    · rw [Pi.single_apply]
      split_ifs <;> simp
    · exact nat_degree_bound_linear_comb n _ _ _ (ih _ _) fun i => ih _ _
    · exact nat_degree_bound_linear_comb n _ _ _ (ih _ _) fun i => ih _ _
    · simp

private theorem absolute_value_zero_le_zero {K : Type} [Field K] [NumberField K] : log_height_single_element (0 : K) ≤ 0 := by
  have := (height_axioms_height_and_lattice_definitions_2 K).1 Unit ∅ fun _ => (0 : K)
  simpa using this

private theorem absolute_value_one_le_zero {K : Type} [Field K] [NumberField K] : log_height_single_element (1 : K) ≤ 0 := by
  have := (height_axioms_height_and_lattice_definitions_2 K).2.1 Unit ∅ fun _ => (0 : K)
  simpa using this

private theorem absolute_value_integer_mul_subadditive {K : Type} [Field K] [NumberField K] (z : ℤ) (D₀ : ℕ)
    (hz : |z| ≤ D₀) (y : K) : log_height_single_element ((z : K) * y) ≤ D₀ + log_height_single_element y := by
  have h0 := ((height_subadditivity_from_normalization height_normalization_conjecture_theorem) K (z : K) y).1
  have h1 := (height_axioms_height_and_lattice_definitions_2 K).2.2.2.1 z
  have h2 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < |(z : ℝ)| + 1)
  have h3 : |(z : ℝ)| ≤ D₀ := by exact_mod_cast hz
  linarith

private theorem log_two_le_one_height_and_lattice_definitions : Real.log 2 ≤ 1 :=
  Real.log_two_lt_d9.le.trans (by norm_num)

private theorem absolute_value_coefficient_bound_linear_combination {K : Type} [Field K] [NumberField K] {m : ℕ} (P : K[X])
    (Q : Fin m → K[X]) (a : Fin m → K) (F A : ℝ) (hF : 0 ≤ F) (hA : 0 ≤ A)
    (hP : ∀ l, log_height_single_element (P.coeff l) ≤ F) (hQ : ∀ i l, log_height_single_element ((Q i).coeff l) ≤ F)
    (ha : ∀ i, log_height_single_element (a i) ≤ A) (l : ℕ) :
    log_height_single_element ((P + ∑ i, C (a i) * X * Q i).coeff l) ≤ (m + 1) * (F + A + 1) := by
  have hmul := fun y z : K => (height_subadditivity_from_normalization height_normalization_conjecture_theorem) K y z
  have h_x_le_qx : ∀ i, log_height_single_element ((X * Q i).coeff l) ≤ F := fun i => by
    cases l with
    | zero => rw [coeff_X_mul_zero]; exact absolute_value_zero_le_zero.trans hF
    | succ l => rw [coeff_X_mul]; exact hQ i l
  have log_height_bound_2 : ∀ i, log_height_single_element (a i * (X * Q i).coeff l) ≤ A + F := fun i =>
    (hmul _ _).1.trans (add_le_add (ha i) (h_x_le_qx i))
  have hsum := (height_axioms_height_and_lattice_definitions_2 K).1 (Fin m) Finset.univ
    (fun i => a i * (X * Q i).coeff l)
  simp only [Finset.card_univ, Fintype.card_fin] at hsum
  have hcoeff : (P + ∑ i, C (a i) * X * Q i).coeff l =
      P.coeff l + ∑ i, a i * (X * Q i).coeff l := by
    simp only [coeff_add, finsetSum_coeff, mul_assoc, coeff_C_mul]
  rw [hcoeff]
  have h1 := (hmul (P.coeff l) (∑ i, a i * (X * Q i).coeff l)).2
  have h2 : ∑ i, log_height_single_element (a i * (X * Q i).coeff l) ≤ m * (A + F) := by
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => log_height_bound_2 i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    linarith
  have nonvanishing_log_representation := log_two_le_one_height_and_lattice_definitions
  have h3 : (m : ℝ) * Real.log 2 ≤ m := mul_le_of_le_one_right (Nat.cast_nonneg m) log_two_le_one_height_and_lattice_definitions
  have h4 := hP l
  nlinarith

private theorem recursive_polynomial_coefficient_bound {K : Type} [Field K] [NumberField K] {s m : ℕ}
    (D D₀ h : ℕ) (c : Fin m → K) (e : Fin m → Fin s → ℤ) (he : ∀ i j, |e i j| ≤ D₀)
    (hc : ∀ i, log_height_single_element (c i) ≤ h) :
    ∀ (n : ℕ) (v : Fin s → ℤ) (b : Fin s → Fin (2 * D)) (l : ℕ),
      log_height_single_element ((recursive_polynomial_construction_height_and_lattice_definitions D c e n v b).coeff l) ≤ n * ((m : ℝ) + 1) ^ n * (h + D₀ + 1) := by
  intro n
  induction n with
  | zero => intro v b l; simpa [recursive_polynomial_construction_height_and_lattice_definitions] using absolute_value_zero_le_zero
  | succ n ih =>
    intro v b l
    have hF : (0 : ℝ) ≤ n * ((m : ℝ) + 1) ^ n * (h + D₀ + 1) := by positivity
    have hB : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * ((m : ℝ) + 1) ^ (n + 1) * (h + D₀ + 1) := by positivity
    have reduce_polynomial_identity_to_S : ((m : ℝ) + 1) * (n * ((m : ℝ) + 1) ^ n * (h + D₀ + 1) + (D₀ + h) + 1) ≤
        ((n + 1 : ℕ) : ℝ) * ((m : ℝ) + 1) ^ (n + 1) * (h + D₀ + 1) := by
      have h1 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ n :=
        one_le_pow₀ (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
      have h2 : (0 : ℝ) ≤ (h : ℝ) + D₀ + 1 := by positivity
      have h3 : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
      push_cast
      rw [pow_succ]
      nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg h3 h2)]
    rw [recursive_polynomial_construction_height_and_lattice_definitions]
    split_ifs with opaque_X_property_from_group_data hu hd
    · rw [Pi.single_apply]
      split_ifs
      · rw [coeff_one]
        split_ifs
        · exact absolute_value_one_le_zero.trans hB
        · exact absolute_value_zero_le_zero.trans hB
      · rw [coeff_zero]
        exact absolute_value_zero_le_zero.trans hB
    · refine (absolute_value_coefficient_bound_linear_combination _ _ _ _ (D₀ + h) hF (by positivity) (fun l => ih _ _ l)
        (fun i l => ih _ _ l) (fun i => ?_) l).trans reduce_polynomial_identity_to_S
      have := absolute_value_integer_mul_subadditive (-e i hu.choose) D₀ (by rw [abs_neg]; exact he _ _) (c i)
      push_cast at this
      linarith [hc i]
    · refine (absolute_value_coefficient_bound_linear_combination _ _ _ _ (D₀ + h) hF (by positivity) (fun l => ih _ _ l)
        (fun i l => ih _ _ l) (fun i => ?_) l).trans reduce_polynomial_identity_to_S
      have := absolute_value_integer_mul_subadditive (e i hd.choose) D₀ (he _ _) (c i)
      linarith [hc i]
    · rw [Pi.zero_apply, coeff_zero]
      exact absolute_value_zero_le_zero.trans hB

theorem matrix_diagonalization_identity_holds : matrix_diagonalization_identity := by
  intro K _ _ σ s m D₀ h c e he hc
  have hD : ((linear_bound_s_D0 s D₀ : ℕ) : ℤ) = 2 * s * D₀ + 1 := by simp [linear_bound_s_D0]
  refine ⟨fun a b => ∑ i, C (c i) * recursive_polynomial_construction_height_and_lattice_definitions (linear_bound_s_D0 s D₀) c e (bound_s_D0 s D₀)
    (centered_index_map (linear_bound_s_D0 s D₀) a + e i) b, ?_, ?_, ?_⟩
  · intro a b
    exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_C_mul_le _ _).trans (recursive_poly_degree_bound _ _ _ _ _ _)
  · intro a b l
    have hR := recursive_polynomial_coefficient_bound (linear_bound_s_D0 s D₀) D₀ h c e he hc (bound_s_D0 s D₀)
    simp only [finsetSum_coeff, coeff_C_mul]
    have log_height_bound_2 : ∀ i, log_height_single_element (c i * (recursive_polynomial_construction_height_and_lattice_definitions (linear_bound_s_D0 s D₀) c e (bound_s_D0 s D₀)
        (centered_index_map (linear_bound_s_D0 s D₀) a + e i) b).coeff l) ≤
        h + bound_s_D0 s D₀ * ((m : ℝ) + 1) ^ bound_s_D0 s D₀ * (h + D₀ + 1) :=
      fun i => ((height_subadditivity_from_normalization height_normalization_conjecture_theorem) K _ _).1.trans
        (add_le_add (hc i) (hR _ _ _))
    have hsum := (height_axioms_height_and_lattice_definitions_2 K).1 (Fin m) Finset.univ (fun i => c i *
      (recursive_polynomial_construction_height_and_lattice_definitions (linear_bound_s_D0 s D₀) c e (bound_s_D0 s D₀)
        (centered_index_map (linear_bound_s_D0 s D₀) a + e i) b).coeff l)
    simp only [Finset.card_univ, Fintype.card_fin] at hsum
    have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => log_height_bound_2 i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have h3 : (m : ℝ) * Real.log 2 ≤ m :=
      mul_le_of_le_one_right (Nat.cast_nonneg m) log_two_le_one_height_and_lattice_definitions
    have hP : (0 : ℝ) ≤ ((m : ℝ) + 1) ^ bound_s_D0 s D₀ := by positivity
    have opaque_X_property_from_group_data : (h : ℝ) + bound_s_D0 s D₀ * ((m : ℝ) + 1) ^ bound_s_D0 s D₀ * (h + D₀ + 1)
        + 1 ≤ ((m : ℝ) + 1) ^ bound_s_D0 s D₀ * (bound_s_D0 s D₀ * (h + D₀ + 1) + 1)
          + h + 1 := by nlinarith
    have hout := mul_le_mul_of_nonneg_left opaque_X_property_from_group_data (Nat.cast_nonneg (α := ℝ) m)
    unfold bound_s_m_D0_h
    push_cast
    nlinarith
  · intro u x hx hrel a
    simp only [eval_map, eval₂_finsetSum, eval₂_mul, eval₂_C, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum]
    have hi : ∀ i, ∑ b, (recursive_polynomial_construction_height_and_lattice_definitions (linear_bound_s_D0 s D₀) c e (bound_s_D0 s D₀)
        (centered_index_map (linear_bound_s_D0 s D₀) a + e i) b).eval₂ σ u *
          monomial_product_height_and_lattice_definitions x (centered_index_map (linear_bound_s_D0 s D₀) b) =
        monomial_product_height_and_lattice_definitions x (centered_index_map (linear_bound_s_D0 s D₀) a + e i) := fun i =>
      recursive_poly_evaluation_identity (linear_bound_s_D0 s D₀) D₀ hD σ c e he u x hx hrel _ _
        (potential_bound_via_decode D₀ a (e i) (he i))
    simp only [hi]
    unfold linear_combination_monomials_height_and_lattice_definitions
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [mult_multiplicative_on_sum hx]; ring

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
